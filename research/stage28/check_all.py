"""Run the Stage 28 research checks or replay the formal audit in Lean's kernel."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CASES = ('tree', 'clip', 'clip_audit', 'cash', 'trajectory', 'decoder', 'epoch',
         'market', 'star', 'oracle', 'parameters', 'univariate', 'threshold',
         'threshold_audit', 'rates')


def run(command, cwd):
    process = subprocess.run(command, cwd=cwd, text=True, capture_output=True)
    output = (process.stdout + process.stderr).strip()
    if process.returncode:
        raise RuntimeError(f'{command} failed\n{output}')
    return output


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def experiments():
    results = {}
    for name in CASES:
        path = HERE / f'{name}.py'
        before = digest(path)
        result = json.loads(run([sys.executable, '-B', str(path)], ROOT))
        assert before == digest(path), f'{path.name} changed during verification'
        results[path.name] = {'sha256': before, 'result': result}
        print(f'Passed {path.name}', flush=True)
    return results


def lean(lake):
    directory = ROOT / 'lean'
    build = run([lake, 'build'], directory)
    version = run([lake, 'env', 'lean', '--version'], directory)
    source = HERE / 'audit.lean'
    declared = set(re.findall(r'^theorem (\w+)', source.read_text(), flags=re.MULTILINE))
    modules = ['LPBounds.FundedCharge24']
    replay = [run([lake, 'env', 'leanchecker', '-v', module], directory) for module in modules]
    with TemporaryDirectory() as tmp:
        package = Path(tmp)
        audit = package / 'Stage28Audit.lean'
        copyfile(source, audit)
        verified_hash = digest(audit)
        lines = run([lake, 'env', 'lean', '-R', tmp, '-o', str(audit.with_suffix('.olean')),
                     str(audit)], directory).splitlines()
        pattern = (r"'Stage28Audit\.(\w+)' (?:depends on axioms: "
                   r"\[([^]]*)\]|does not depend on any axioms)")
        permitted = {'propext', 'Classical.choice', 'Quot.sound'}
        found = set()
        for line in lines:
            match = re.fullmatch(pattern, line)
            assert match, line
            found.add(match[1])
            assert not match[2] or set(match[2].split(', ')) <= permitted, line
        assert found == declared and len(lines) == len(declared) > 0
        paths = run([lake, 'env', 'printenv', 'LEAN_PATH'], directory)
        modules.append('Stage28Audit')
        replay.append(run([lake, 'env', 'env', f'LEAN_PATH={tmp}{os.pathsep}{paths}',
                           'leanchecker', '-v', modules[-1]], directory))
    assert all(f'replaying {mod}' in output for mod, output in zip(modules, replay))
    assert verified_hash == digest(source), 'audit.lean changed during verification'
    print(build, *replay, *lines, sep='\n')
    return {'utc': datetime.now(timezone.utc).isoformat(timespec='seconds'), 'version': version,
            'formal_library_tree': run(['git', 'rev-parse', 'HEAD:lean'], ROOT),
            'build': build, 'kernel_replays': replay, 'source': source.name,
            'source_sha256': verified_hash, 'axioms': lines,
            'scope': 'Funded charge module and the named local lemmas and rational schedules. '
                     'The complete solver and complexity derivation also use the written proofs.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--record', type=Path)
    options = parser.parse_args()
    results = lean(options.lake) if options.lean else experiments()
    if options.record:
        options.record.write_text(json.dumps(results, indent=2, ensure_ascii=False)+'\n')
