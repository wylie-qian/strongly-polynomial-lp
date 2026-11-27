"""Rebuild the stage-23 experiment receipt using the project runner."""

from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    results = {}
    for path in sorted(here.glob("*.py")):
        if path.name == "check_all.py":
            continue
        process = subprocess.run([sys.executable, "-B", str(path)], cwd=here,
                                 check=True, capture_output=True, text=True)
        results[path.name] = {"sha256": sha256(path.read_bytes()).hexdigest(),
                              "output": process.stdout.splitlines()}
        print(f"Passed {path.name}", flush=True)
    if args.record:
        args.record.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
