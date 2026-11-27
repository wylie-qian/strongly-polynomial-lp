"""Reproduce Stage 26's exact experiments and optionally save a source-hashed receipt."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    results = {}
    for name in ('basis', 'epoch', 'geometry', 'support', 'tree'):
        path = here / f'{name}.py'
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=here,
                             capture_output=True, text=True, check=True)
        results[path.name] = {'sha256': sha256(path.read_bytes()).hexdigest(),
                              'result': json.loads(run.stdout)}
        print(f'Passed {path.name}', flush=True)
    if args.record:
        args.record.write_text(json.dumps(results, indent=2, ensure_ascii=False) + '\n')


if __name__ == '__main__':
    main()
