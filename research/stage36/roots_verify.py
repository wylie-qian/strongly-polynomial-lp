"""Compile and independently kernel-replay the four Stage36 roots theorems."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'Stage36RootsAudit'


def run(command, directory):
    result = subprocess.run(command, cwd=directory, text=True, capture_output=True, check=True)
    return result.stdout.strip()


def verify(lake):
    directory = ROOT/'lean'
    source = HERE/'roots_audit.lean'
    before = sha256(source.read_bytes()).hexdigest()
    expected = set(re.findall(r'^theorem (\w+)', source.read_text(), re.MULTILINE))
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    with TemporaryDirectory() as temp:
        audit = Path(temp)/(MODULE+'.lean')
        copyfile(source, audit)
        traces = run([lake, 'env', 'lean', '-R', temp, '-o', str(audit.with_suffix('.olean')),
                      str(audit)], directory).splitlines()
        found = set()
        for line in traces:
            match = re.fullmatch(rf"'{MODULE}\.(\w+)' depends on axioms: \[([^]]*)\]", line)
            assert match is not None, line
            found.add(match[1])
            assert set(match[2].split(', ')) <= allowed, line
        assert found == expected and len(found) == 4
        search = run([lake, 'env', 'printenv', 'LEAN_PATH'], directory)
        replay = run([lake, 'env', 'env', f'LEAN_PATH={temp}{os.pathsep}{search}',
                      'leanchecker', '-v', MODULE], directory)
        assert 'replaying '+MODULE in replay
    assert before == sha256(source.read_bytes()).hexdigest()
    return {'utc': datetime.now(timezone.utc).isoformat(timespec='seconds'),
            'version': run([lake, 'env', 'lean', '--version'], directory),
            'source': source.name, 'source_sha256': before, 'theorem_count': len(found),
            'axioms': traces, 'independent_kernel_replay': replay,
            'scope': 'Finite strict homogeneous rows admit a positive perturbation outside any '
                     'already fixed zero set; no additional coordinate is forced zero by these '
                     'rows alone. The calibration visibility-to-strictness bridge is written '
                     'and independently rationally tested, not asserted as formalized here.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--record', type=Path, default=HERE/'roots_lean.json')
    args = parser.parse_args()
    report = verify(args.lake)
    args.record.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
    print(json.dumps(report, ensure_ascii=False, sort_keys=True))
