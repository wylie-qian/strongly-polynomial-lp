"""Build, replay project declarations in the kernel, and audit each public theorem."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def run(*args):
    result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(args)}\n{result.stdout}\n{result.stderr}")
    return result.stdout.strip()


def local_imports(module, files):
    if module in files:
        return
    path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    source = path.read_text()
    files[module] = (path, source)
    for dependency in re.findall(r"^import (LPBounds(?:\.\w+)+)$", source, re.M):
        local_imports(dependency, files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", help="Top-level result, e.g. LPBounds.GeneralLP")
    parser.add_argument("--record", type=Path, help="Write the verified result as JSON")
    options = parser.parse_args()
    if not re.fullmatch(r"LPBounds(?:\.\w+)*", options.module):
        parser.error("expected a project module")
    files = {}
    local_imports(options.module, files)
    run("lake", "build", options.module)
    print("Kernel replay:", ", ".join(sorted(files)), flush=True)
    # Replay with the module's pinned imported environment, one local target
    # at a time to bound the proof checker's peak memory usage.
    for module in sorted(files):
        run("lake", "env", "leanchecker", "-v", module)
    names = []
    for _, source in files.values():
        public = re.findall(r"^(?:@\[[^\n]+?\]\s*)?(?:theorem|lemma)\s+([\w.']+)", source, re.M)
        names.extend("LPBounds." + name for name in public)
    names.sort()
    if not names or len(set(names)) != len(names):
        raise ValueError("empty or ambiguous theorem inventory")
    with TemporaryDirectory() as scratch:
        audit = Path(scratch) / "Audit.lean"
        audit.write_text("import " + options.module + "\n" +
                         "".join("#print axioms " + name + "\n" for name in names))
        log = run("lake", "env", "lean", str(audit))
    checked = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)", log)
    axioms = sorted({axiom.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
                     for axiom in group.split(",") if axiom.strip()})
    if Counter(checked) != Counter(names) or set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(log)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    result = {"entry": options.module, "lean": run("lake", "env", "lean", "--version"),
              "mathlib": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
              "lake_build": "passed", "leanchecker_local_modules": "passed",
              "sha256": {str(path.relative_to(ROOT)): sha256(source.encode()).hexdigest()
                         for path, source in sorted(files.values())},
              "public_theorems": names, "axioms": axioms}
    if options.record:
        options.record.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(f"{len(files)} local modules replayed, {len(names)} public theorems audited")
    print("Axioms:", ", ".join(axioms))


if __name__ == "__main__":
    main()
