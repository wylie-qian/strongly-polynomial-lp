"""Restore the exact public Lean release and manifest-locked dependencies.

Uses normal official HTTPS and git endpoints. It does not alter published
repository sources, weaken network restrictions, or treat an old proof log
as a fresh verification. Run lean_verify.py separately for kernel replays.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from research.stage37.lean_verify import formal_tree
VERSION = "4.34.1"
COMPILER = "5045d0056413266e57c625dcd7c365b10e377c52"
ASSET = f"lean-{VERSION}-linux.tar.zst"
URL = f"https://github.com/leanprover/lean4/releases/download/v{VERSION}/{ASSET}"
# This equals the digest field of the official GitHub release asset.
SHA256 = "47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4"


def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{command} failed\n{result.stdout}")
    return result.stdout.strip()


def restore(runtime):
    runtime.mkdir(parents=True, exist_ok=True)
    archive = runtime / ASSET
    if not archive.exists():
        run(["curl", "-fL", "--retry", "2", "--connect-timeout", "30",
             "--max-time", "480", "-o", str(archive), URL], runtime)
    with archive.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    assert actual == SHA256, "Downloaded Lean release digest differs from official pinned asset"
    toolchain = runtime / f"lean-{VERSION}-linux"
    if not (toolchain / "bin/lean").exists():
        run(["tar", "--zstd", "-xf", str(archive), "-C", str(runtime)], runtime)
    env = os.environ.copy()
    env["PATH"] = str(toolchain / "bin") + os.pathsep + env["PATH"]
    version = run([str(toolchain / "bin/lean"), "--version"], runtime)
    assert VERSION in version and COMPILER in version

    directory = ROOT / "lean"
    manifest = json.loads((directory / "lake-manifest.json").read_text())
    packages = directory / manifest["packagesDir"]
    packages.mkdir(parents=True, exist_ok=True)
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    linked = packages / "mathlib"
    if not linked.exists():
        source = runtime / "mathlib"
        if not source.exists():
            run(["git", "clone", "--no-checkout", "--filter=blob:none",
                 mathlib["url"], str(source)], runtime)
        if run(["git", "rev-parse", "HEAD"], source) != mathlib["rev"]:
            run(["git", "checkout", "--detach", mathlib["rev"]], source)
        linked.symlink_to(source, target_is_directory=True)
    assert run(["git", "rev-parse", "HEAD"], linked) == mathlib["rev"]

    imports = {"Mathlib.Analysis.Convex.Basic", "Mathlib.Tactic"}
    for source in (directory / "LPBounds").glob("*.lean"):
        for line in source.read_text().splitlines():
            if line.startswith("import Mathlib"):
                imports.update(line.split()[1:])
    cache = run(["lake", "exe", "cache", "get", *sorted(imports)], directory, env)
    (runtime / "full_import_cache.log").write_text(cache + "\n")
    locked = {}
    for package in manifest["packages"]:
        head = run(["git", "rev-parse", "HEAD"], packages / package["name"])
        assert head == package["rev"], (package["name"], head, package["rev"])
        locked[package["name"]] = head
    build = run(["lake", "build"], directory, env)
    tree, tree_method = formal_tree(directory)
    return {
        "utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "restored_from_commit": "81335fc51b199fd8709dd3b2aee9820f74ff749d",
        "version": version,
        "formal_library_tree": tree, "formal_tree_verification": tree_method,
        "build": build,
        "toolchain_asset": {"url": URL, "bytes": archive.stat().st_size,
                            "sha256": actual, "official_release_digest": "sha256:" + SHA256},
        "locked_dependencies_verified": locked,
        "mathlib_cache": "Official lake cache get; all formal-library direct imports plus coverage imports",
        "method": "Official release download and digest check; normal public GitHub git checkout; manifest-pinned lake dependencies; official mathlib cache; fresh full library build",
        "kernel_replays_recorded_separately": "lean_run.json",
        "scope": "Fresh environment restoration and build only; kernel theorem validation is independently recorded by lean_verify.py.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runtime", type=Path, default=ROOT.parents[1] / "lean_runtime")
    parser.add_argument("--record", type=Path, default=HERE / "lean_restore.json")
    options = parser.parse_args()
    record = restore(options.runtime.resolve())
    options.record.write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(record, ensure_ascii=False, indent=2))
