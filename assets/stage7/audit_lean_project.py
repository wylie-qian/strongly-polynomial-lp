"""Build and audit every named theorem in the local proof collection.

The audit concerns the declared theorem statements, not an unformalized
whole-algorithm correctness or runtime claim.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / ("lean" if (ROOT / "lean").is_dir() else "lp_lean")

def remove_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif not depth and text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
        else:
            out.append(text[i] if depth == 0 or text[i] == "\n" else " ")
            i += 1
    assert depth == 0
    return "".join(out)

def inventory(path):
    stack, names = [], []
    for line in remove_comments(path.read_text()).splitlines():
        text = line.strip()
        match = re.match(r"namespace\s+(\S+)", text)
        if match:
            stack.append(("namespace", match[1]))
            continue
        match = re.match(r"(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$", text)
        if match:
            stack.append(("section", match[1] or ""))
            continue
        match = re.match(r"end(?:\s+(\S+))?\s*$", text)
        if match:
            assert stack, (path.name, text)
            kind, name = stack.pop()
            assert not match[1] or name == match[1], (path.name, name, match[1])
            continue
        match = re.match(r"(?:protected\s+)?(?:theorem|lemma)\s+([^\s({:]+)", text)
        if match:
            prefix = ".".join(name for kind, name in stack if kind == "namespace")
            names.append(prefix + "." + match[1])
    assert not stack, (path.name, stack)
    return names

def run(name, cmd):
    result = subprocess.run(cmd, cwd=PROJECT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (PROJECT / (name + ".log")).write_text(result.stdout)
    print(name, "exit", result.returncode, flush=True)
    if result.returncode:
        print(result.stdout)
        sys.exit(result.returncode)
    return result.stdout

def main():
    files = sorted((PROJECT / "LPCompression").glob("*.lean"))
    grouped = {path.name: inventory(path) for path in files}
    names = [name for group in grouped.values() for name in group]
    assert len(names) == len(set(names))
    modules = {name: len(group) for name, group in grouped.items()}
    imports = "".join("import LPCompression." + path.stem + "\n" for path in files)
    (PROJECT / "LPCompression.lean").write_text(imports)
    (PROJECT / "Audit.lean").write_text(
        "import LPCompression\n\n" +
        "\n".join("#print axioms " + name for name in names) + "\n")
    run("build", ["lake", "build"])
    output = run("axioms", ["lake", "env", "lean", "Audit.lean"])
    observations = []
    checked = []
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        checked.append(match[1])
        observations.extend(s.strip() for s in match[2].split(",") if s.strip())
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        checked.append(match[1])
    assert Counter(checked) == Counter(names), (
        "Missing or duplicated audit lines", set(names)-set(checked), set(checked)-set(names))
    observed = set(observations)
    assert observed <= {"propext", "Classical.choice", "Quot.sound"}, observed
    assert "sorryAx" not in output
    inv = {"count": len(names), "modules": modules, "theorems": names}
    (PROJECT / "theorem_inventory.json").write_text(json.dumps(inv, indent=2) + "\n")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    status = {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "toolchain": version,
        "mathlib_commit": "d13f23b723b8a846827a245b89c10fc7d3f11612",
        "source_paper_commit": "92b516ef8e2abf66c3db7aa31438d3010bc7956f",
        "build_command": "lake build",
        "build_exit_code": 0,
        "audit_command": "lake env lean Audit.lean",
        "audit_exit_code": 0,
        "named_theorems": len(names),
        "modules": modules,
        "axioms_observed": sorted(observed),
        "sorryAx_observed": False,
        "full_lp_solver_formalized": False,
        "whole_algorithm_big_o_formalized": False,
        "sha256": {str(path.relative_to(PROJECT)): sha256(path.read_bytes()).hexdigest()
                   for path in files},
    }
    (PROJECT / "BUILD_STATUS.json").write_text(json.dumps(status, indent=2) + "\n")
    print(json.dumps({"theorems":len(names), "modules":modules,
                      "axioms":sorted(observed)}, indent=2))

if __name__ == "__main__":
    main()
