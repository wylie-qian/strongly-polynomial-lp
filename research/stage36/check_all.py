"""Replay every Stage36 exact suite, or build and kernel-check both Lean modules."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.stage29.check_all import experiments
from research.stage36.calibration_lean_verify import verify as verify_coverage
from research.stage36.roots_verify import verify as verify_roots


CASES = ('calibration_registers', 'labels', 'roots', 'selector', 'repair', 'rates')


def checks():
    report = experiments(HERE, CASES)
    for name in CASES:
        (HERE/(name+'.json')).write_text(json.dumps(
            report[name+'.py']['result'], ensure_ascii=False, indent=2, sort_keys=True)+'\n')
    return report


def lean(lake):
    coverage = verify_coverage(lake)
    roots = verify_roots(lake)
    assert coverage['theorem_count']+roots['theorem_count'] == 6
    return {'coverage': coverage, 'roots': roots, 'new_theorem_count': 6,
            'scope': 'Constructive capped-coverage saturation and finite strict-row '
                     'perturbation/no-new-zero. Full LP complexity still uses written proofs.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--record', type=Path)
    options = parser.parse_args()
    report = lean(options.lake) if options.lean else checks()
    if options.record:
        options.record.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
