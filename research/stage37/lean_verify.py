"""Compile the unchanged coverage theorem and the Stage37 label bridge.

Full mode also builds the formal library and independently replays each
local proof module and FundedCharge24 in leanchecker.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASELINE = "81335fc51b199fd8709dd3b2aee9820f74ff749d"
FORMAL_TREE = "1409b220ff3c26cce0882361078a5fdaacad73d5"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command, cwd):
    result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{command} failed\n{result.stdout}")
    return result.stdout.strip()


def formal_tree(directory):
    """Reconstruct the published Git tree even before restored git metadata.

    Only .lake is generated here. Requiring the exact published tree digest
    verifies every remaining path, file mode and byte; it is not an assumed
    tree identifier or a replacement for checking the restored sources.
    """
    def object_id(kind, data):
        header = kind.encode() + b" " + str(len(data)).encode() + b"\0"
        return hashlib.sha1(header + data).digest()

    def subtree(path):
        entries = []
        for child in path.iterdir():
            if child.name == ".lake":
                continue
            name = child.name.encode()
            if child.is_symlink():
                mode, oid, key = b"120000", object_id("blob", os.readlink(child).encode()), name
            elif child.is_dir():
                mode, oid, key = b"40000", subtree(child), name + b"/"
            else:
                mode = b"100755" if child.stat().st_mode & 0o111 else b"100644"
                oid, key = object_id("blob", child.read_bytes()), name
            entries.append((key, mode + b" " + name + b"\0" + oid))
        return object_id("tree", b"".join(value for _, value in sorted(entries)))

    reconstructed = subtree(directory).hex()
    assert reconstructed == FORMAL_TREE, (reconstructed, FORMAL_TREE)
    tree = subprocess.run(["git", "rev-parse", "HEAD:lean"], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    method = "Git objects reconstructed from every local formal source; exact published tree matched"
    if tree.returncode == 0:
        assert tree.stdout.strip() == reconstructed
        method += "; HEAD:lean independently matched"
    return reconstructed, method


def verify(lake="lake", compile_only=False):
    directory = ROOT / "lean"
    build = None if compile_only else run([lake, "build"], directory)
    version = run([lake, "env", "lean", "--version"], directory)
    search = run([lake, "env", "printenv", "LEAN_PATH"], directory)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    inputs = [("Stage36Audit", ROOT / "research/stage36/audit.lean"),
              ("Stage37Audit", HERE / "audit.lean")]
    records, replays = {}, []
    if not compile_only:
        replays.append(run([lake, "env", "leanchecker", "-v", "LPBounds.FundedCharge24"], directory))
    with TemporaryDirectory() as temp:
        environment = [lake, "env", "env", f"LEAN_PATH={temp}{os.pathsep}{search}"]
        for module, source in inputs:
            local = Path(temp) / (module + ".lean")
            shutil.copyfile(source, local)
            before = digest(local)
            expected = set(re.findall(r"^theorem (\w+)", local.read_text(), flags=re.MULTILINE))
            traces = run([*environment, "lean", "-R", temp, "-o",
                          str(local.with_suffix(".olean")), str(local)], directory).splitlines()
            found = set()
            for line in traces:
                match = re.fullmatch(rf"'{module}\.(\w+)' (?:depends on axioms: \[([^]]*)\]"
                                     r"|does not depend on any axioms)", line)
                assert match, line
                found.add(match[1])
                assert not match[2] or set(match[2].split(", ")) <= allowed, line
            assert found == expected and len(traces) == len(expected) > 0
            assert digest(source) == before
            if not compile_only:
                replay = run([*environment, "leanchecker", "-v", module], directory)
                assert "replaying " + module in replay
                replays.append(replay)
            records[module] = {"source": str(source.relative_to(ROOT)),
                               "source_sha256": before, "theorem_count": len(traces),
                               "axioms": traces}
            print(f"Compiled {module}: {len(traces)} named theorems", flush=True)
    tree, tree_method = formal_tree(directory)
    return {"utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "baseline_commit": BASELINE, "version": version,
            "formal_library_tree": tree, "formal_tree_verification": tree_method,
            "full_library_build": build, "kernel_replays": replays,
            "compiled_only": compile_only, "modules": records,
            "scope": ("Actual finite chart and coverage label theorems only. Numerical LP "
                      "optimization, original-circuit price normalization, the whole decoder "
                      "and end-to-end solver complexity still use the written proofs.")}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--compile-only", action="store_true")
    parser.add_argument("--record", type=Path, default=HERE / "lean_run.json")
    options = parser.parse_args()
    result = verify(options.lake, options.compile_only)
    if not options.compile_only:
        options.record.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(result, ensure_ascii=False, indent=2))
