"""Run the eight Stage 27 checks or replay the Lean audit with the pinned toolchain."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CASES = ('decoder', 'width', 'market', 'flow', 'trajectory', 'cash', 'alternatives', 'rates')


def run(command, cwd):
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f"{command} failed\n{result.stdout}\n{result.stderr}")
    return (result.stdout + result.stderr).strip()


def sha(file):
    return sha256(file.read_bytes()).hexdigest()


def python_checks():
    results = {}
    for name in CASES:
        script = HERE / f'{name}.py'
        output = run([sys.executable, '-B', str(script)], ROOT)
        results[script.name] = {'sha256': sha(script), 'result': (
            output.splitlines() if name == 'width' else json.loads(output))}
        print(f'Passed {script.name}', flush=True)
    return results


def lean_checks(lake):
    directory = ROOT / 'lean'
    version = run([lake, 'env', 'lean', '--version'], directory)
    build = run([lake, 'build'], directory)
    replays = []
    for module in ('LPBounds.PooledMarket24', 'LPBounds.Decoder24'):
        result = run([lake, 'env', 'leanchecker', '-v', module], directory)
        assert f'replaying {module}' in result
        replays.append(result)
    source = HERE / 'audit.lean'
    audit = run([lake, 'env', 'lean', str(source)], directory)
    lines = audit.splitlines()
    assert len(lines) == 5 and all(line.startswith("'Stage27Audit.") and
                                   line.endswith('[propext, Classical.choice, Quot.sound]')
                                   for line in lines), audit
    print(build, *replays, *lines, sep='\n')
    return {'utc': datetime.now(timezone.utc).isoformat(timespec='seconds'),
            'version': version, 'formal_library_tree': run(['git', 'rev-parse', 'HEAD:lean'], ROOT),
            'build': build, 'kernel_replays': replays, 'source': source.name,
            'source_sha256': sha(source), 'axioms': lines,
            'scope': 'Existing library, actual kernel replays, short-kernel implication, '
                     'mixture error, settled cash, and the two rational schedules.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--record', type=Path)
    args = parser.parse_args()
    result = lean_checks(args.lake) if args.lean else python_checks()
    if args.record:
        args.record.write_text(json.dumps(result, indent=2, ensure_ascii=False)+'\n')
