"""Replay all Stage 21 numerical checks and optionally record their output."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CHECKS = (
    "check_block_cost.py", "full_market.py", "implicit_index.py",
    "check_calibration_digits.py", "check_market_summary.py", "aggregation.py",
    "market_table_audit.py", "scaling.py", "radius_checks.py", "tree_candidate.py",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path, help="Write the completed checks as JSON")
    args = parser.parse_args()
    results = {}
    for name in CHECKS:
        source = HERE / name
        run = subprocess.run([sys.executable, "-B", str(source)], cwd=HERE,
                             text=True, stdout=subprocess.PIPE, check=True)
        results[name] = {"sha256": sha256(source.read_bytes()).hexdigest(),
                         "output": run.stdout.splitlines()}
        print(f"Passed {name}", flush=True)
    if args.record:
        args.record.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
