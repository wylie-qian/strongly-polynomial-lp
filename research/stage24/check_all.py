"""Run each Stage 24 experiment and save the results alongside source digests."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    options = parser.parse_args()
    here = Path(__file__).resolve().parent
    results = {}
    for name in ("calibration.py", "cold.py", "pooled.py", "rates.py", "side_checks.py", "tree.py"):
        path = here / name
        process = subprocess.run([sys.executable, "-B", str(path)], cwd=here,
                                 capture_output=True, text=True)
        if process.returncode:
            raise SystemExit(f"{name}\n{process.stdout}\n{process.stderr}")
        try:
            result = json.loads(process.stdout)
        except json.JSONDecodeError:
            result = process.stdout.splitlines()
        results[name] = {"sha256": sha256(path.read_bytes()).hexdigest(), "result": result}
        print(f"Passed {name}", flush=True)
    if options.record:
        options.record.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
