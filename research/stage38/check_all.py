#!/usr/bin/env python3
"""Reproduce Stage38 exact rational audits and verify the delivery manifest.

Run from a complete repository checkout. No third-party Python packages are
needed. This command does not install Lean; lean_verify.py runs that audit.
"""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCRIPTS = ("original_incidence.py", "cycle_compression.py", "ft_compression.py",
           "check_lp_transfer.py", "market_plateau_checks.py")
RESULTS = ("original_incidence.json", "cycle_compression_checks.json",
           "ft_compression_checks.json", "lp_transfer_checks.json", "market_plateau_checks.json")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(skip_manifest=False):
    manifest = HERE / "delivery_manifest.json"
    if manifest.exists() and not skip_manifest:
        for path, expected in json.loads(manifest.read_text())["sha256"].items():
            assert sha(ROOT / path) == expected, (path, "source differs from delivered manifest")
    runs = []
    for name, result_name in zip(SCRIPTS, RESULTS):
        command = [sys.executable, "-B", str(HERE / name)]
        completed = subprocess.run(command, cwd=ROOT, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if completed.returncode:
            raise RuntimeError(f"{name} exited {completed.returncode}\n{completed.stdout}")
        result = HERE / result_name
        runs.append({"script": str((HERE / name).relative_to(ROOT)),
                     "source_sha256": sha(HERE / name), "exit_code": completed.returncode,
                     "result": str(result.relative_to(ROOT)), "result_sha256": sha(result)})
        print(f"Passed {name}", flush=True)
    return {"utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "baseline_commit": "d496d548f26917b7288fcd6997d230cb3d680cd4",
            "python": sys.version.split()[0], "runs": runs, "success": True,
            "scope": "Exact finite audits, not an empirical proof of asymptotic runtime. Short LP/canonical enumeration is used only by reference checks."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-manifest", action="store_true",
                        help="For maintaining an edited checkout; default verifies delivered sources.")
    args = parser.parse_args()
    record = check(args.skip_manifest)
    (HERE / "checks.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(record, ensure_ascii=False, indent=2))
