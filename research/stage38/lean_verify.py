#!/usr/bin/env python3
"""Build Stage38 and independently replay every new formal module.

The old Stage37 frozen-tree verifier is intentionally left unchanged. This
version audits the current files and manifest pins, recording their actual
hashes. Build jobs and named theorems are recorded separately.
"""
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ("CycleCompression", "DirectGeometry", "MarketPlateau", "FTCompression")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command, cwd):
    completed = subprocess.run(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if completed.returncode:
        raise RuntimeError(f"Command failed ({completed.returncode}): {command}\n{completed.stdout}")
    return completed.stdout.strip()


def verify(lake):
    directory = ROOT / "lean"
    build = run([lake, "build"], directory)
    version = run([lake, "env", "lean", "--version"], directory)
    assert "4.34.1" in version and "5045d0056413266e57c625dcd7c365b10e377c52" in version
    manifest = json.loads((directory / "lake-manifest.json").read_text())
    locked = {}
    for package in manifest["packages"]:
        head = run(["git", "rev-parse", "HEAD"], directory / manifest["packagesDir"] / package["name"])
        assert head == package["rev"], (package["name"], head, package["rev"])
        locked[package["name"]] = head
    records = {}
    for short in MODULES:
        module = "LPBounds." + short
        source = directory / "LPBounds" / (short + ".lean")
        names = re.findall(r"^theorem (\w+)", source.read_text(), flags=re.MULTILINE)
        assert names and len(names) == len(set(names))
        before = sha256(source)
        with TemporaryDirectory() as temp:
            audit = Path(temp) / "Audit.lean"
            audit.write_text("import " + module + "\nset_option format.width 10000\n" +
                             "\n".join("#print axioms " + module + "." + n for n in names) + "\n")
            output = run([lake, "env", "lean", str(audit)], directory)
        seen, axiom_lines = set(), []
        pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
        assert not pattern.sub("", output).strip(), output
        for matched in pattern.finditer(output):
            seen.add(matched[1])
            assert not matched[2] or {a.strip() for a in matched[2].split(",")} <= ALLOWED_AXIOMS, matched[0]
            axiom_lines.append(" ".join(matched[0].split()))
        assert seen == {module + "." + n for n in names}
        replay = run([lake, "env", "leanchecker", "-v", module], directory)
        assert "replaying " + module in replay
        assert before == sha256(source)
        records[module] = {"source": str(source.relative_to(ROOT)), "source_sha256": before,
                           "named_theorems": names, "theorem_count": len(names),
                           "axiom_audit": axiom_lines, "kernel_replay": replay}
        print(f"Verified {module}: {len(names)} named theorems", flush=True)
    return {"utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "baseline_commit": "d496d548f26917b7288fcd6997d230cb3d680cd4",
            "lean_version": version, "locked_dependencies": locked,
            "full_library_build": build, "named_theorems_total": sum(v["theorem_count"] for v in records.values()),
            "modules": records, "success": True,
            "scope": "Local algebra, actual determinant linearity, sign transfer, signed graph closure/rank and allocation identities. No formalized whole LP solver, LLL termination, all graph construction, or general runtime theorem.",
            "verifier_sha256": sha256(Path(__file__))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--record", type=Path, default=HERE / "lean_verification.json")
    args = parser.parse_args()
    result = verify(args.lake)
    args.record.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k:v for k,v in result.items() if k != "modules"}, ensure_ascii=False, indent=2))
