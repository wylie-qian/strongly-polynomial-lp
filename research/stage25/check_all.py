"""Run the six Stage 25 checks and optionally record the results and source digests."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    programs = (("calibration.py",), ("cells.py",), ("charge.py",),
                ("hit.py",), ("market.py", "--delayed"), ("rates.py",))
    results = {}
    for name, *options in programs:
        path = here / name
        run = subprocess.run([sys.executable, "-B", str(path), *options], cwd=here,
                             capture_output=True, text=True)
        if run.returncode:
            raise SystemExit(f"{name} exited {run.returncode}\n{run.stdout}\n{run.stderr}")
        try:
            output = json.loads(run.stdout)
        except json.JSONDecodeError:
            output = run.stdout.splitlines()
        results[name] = {"arguments": options, "sha256": sha256(path.read_bytes()).hexdigest(),
                         "result": output}
        print(f"Passed {' '.join([name, *options])}", flush=True)
    if args.record:
        args.record.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
