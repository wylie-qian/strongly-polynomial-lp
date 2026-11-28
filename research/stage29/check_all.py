"""Run the round's exact checks or build and replay its Lean module."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
from shutil import copyfile
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from research.stage28.check_all import digest, run

CASES = ('pay', 'geometry', 'interfaces', 'calibration', 'epoch', 'path', 'reserve', 'rates')


def experiments(here=HERE, cases=CASES):
    result = {}
    for name in cases:
        source = here / (name+'.py')
        before = digest(source)
        result[source.name] = {'sha256': before, 'result': json.loads(
            run([sys.executable, '-B', str(source)], ROOT))}
        assert before == digest(source), f'{source.name} changed during verification'
        print(f'Passed {source.name}', flush=True)
    return result


def lean(lake, here=HERE, local_module='Stage29Audit'):
    directory = ROOT / 'lean'
    build = run([lake, 'build'], directory)
    version = run([lake, 'env', 'lean', '--version'], directory)
    source = here / 'audit.lean'
    expected = set(re.findall(r'^theorem (\w+)', source.read_text(), flags=re.MULTILINE))
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    base_module = 'LPBounds.FundedCharge24'
    base = run([lake, 'env', 'leanchecker', '-v', base_module], directory)
    with TemporaryDirectory() as temp:
        audit = Path(temp) / (local_module+'.lean')
        copyfile(source, audit)
        before = digest(audit)
        traces = run([lake, 'env', 'lean', '-R', temp, '-o', str(audit.with_suffix('.olean')),
                      str(audit)], directory).splitlines()
        found = set()
        for line in traces:
            pattern = (rf"'{local_module}\.(\w+)' (?:depends on axioms: \[([^]]*)\]"
                       r"|does not depend on any axioms)")
            m = re.fullmatch(pattern, line)
            assert m, line
            found.add(m[1])
            assert not m[2] or set(m[2].split(', ')) <= allowed, line
        assert found == expected and len(traces) == len(expected) > 0
        search = run([lake, 'env', 'printenv', 'LEAN_PATH'], directory)
        local = run([lake, 'env', 'env', f'LEAN_PATH={temp}{os.pathsep}{search}',
                     'leanchecker', '-v', local_module], directory)
    assert 'replaying '+base_module in base and 'replaying '+local_module in local
    assert digest(source) == before
    print(build, base, local, *traces, sep='\n')
    return {'utc': datetime.now(timezone.utc).isoformat(timespec='seconds'), 'version': version,
            'formal_library_tree': run(['git', 'rev-parse', 'HEAD:lean'], ROOT),
            'build': build, 'kernel_replays': [base, local], 'source': source.name,
            'source_sha256': before, 'theorem_count': len(traces), 'axioms': traces,
            'scope': 'The funded charge module and the named local theorems were kernel-replayed. '
                     'The full market construction and end-to-end solver also use the written proofs.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--record', type=Path)
    options = parser.parse_args()
    report = lean(options.lake) if options.lean else experiments()
    if options.record:
        options.record.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
