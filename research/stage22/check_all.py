"""Run the independent stage-22 checks and record the source and output of each."""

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
    checks = sorted(path for path in here.glob("*.py") if path.name != "check_all.py")
    results = {}
    for path in checks:
        process = subprocess.run([sys.executable, "-B", str(path)], cwd=here, check=True,
                                 stdout=subprocess.PIPE, text=True)
        results[path.name] = {"sha256": sha256(path.read_bytes()).hexdigest(),
                              "output": process.stdout.splitlines()}
        print(f"Passed {path.name}", flush=True)
    if options.record:
        options.record.write_text(json.dumps(results, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
