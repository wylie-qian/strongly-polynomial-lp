"""Compile and independently kernel-replay the Stage 38 market plateau module.

This deliberately checks the new module and its exact source hash, without
claiming that Stage 37's frozen whole-source-tree hash still describes Stage 38.
"""
from datetime import datetime,timezone
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,re,subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
MODULE='LPBounds.MarketPlateau'

def run(args,cwd):
    result=subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f'{args}: exit {result.returncode}\n{result.stdout}')
    return result.stdout.strip()

def verify():
    source=ROOT/'lean/LPBounds/MarketPlateau.lean'
    before=hashlib.sha256(source.read_bytes()).hexdigest()
    expected=set(re.findall(r'^theorem (\w+)',source.read_text(),flags=re.M))
    assert len(expected)==14
    assert not re.search(r'\b(sorry|admit)\b|^axiom\s',source.read_text(),flags=re.M)
    directory=ROOT/'lean'
    version=run(['lake','env','lean','--version'],directory)
    build=run(['lake','build',MODULE],directory)
    with TemporaryDirectory() as temp:
        audit=Path(temp)/'MarketPlateauAxioms.lean'
        audit.write_text(f'import {MODULE}\n'+''.join(f'#print axioms {MODULE}.{name}\n' for name in sorted(expected)))
        output=run(['lake','env','lean',str(audit)],directory)
    found=set();allowed={'propext','Classical.choice','Quot.sound'}
    pattern=re.compile(r"'LPBounds\.MarketPlateau\.(\w+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    matches=list(pattern.finditer(output))
    assert not pattern.sub('',output).strip(),output
    traces=[]
    for match in matches:
        found.add(match[1])
        axioms=set(a.strip() for a in match[2].split(',')) if match[2] else set()
        assert axioms<=allowed,match[0]
        traces.append(' '.join(match[0].split()))
    assert found==expected and len(traces)==14
    replay=run(['lake','env','leanchecker','-v',MODULE],directory)
    assert 'replaying '+MODULE in replay
    assert hashlib.sha256(source.read_bytes()).hexdigest()==before
    result={'utc':datetime.now(timezone.utc).isoformat(timespec='seconds'),'version':version,
        'module':MODULE,'source':'lean/LPBounds/MarketPlateau.lean','source_sha256':before,
        'theorem_count':len(expected),'build':build,'axioms':traces,'kernel_replay':replay,
        'scope':'Signed reachability, consistency, support rank, allocation saturation, normal compression, and uniform-profile lifting. The entire market algorithm, first-event extraction, polyhedral optimization, and total strict-phase bound are not formalized here.'}
    (HERE/'market_plateau_lean.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps(result,ensure_ascii=False,indent=2))
if __name__=='__main__':verify()
