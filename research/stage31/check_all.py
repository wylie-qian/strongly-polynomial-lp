"""Reproduce the stage's exact checks or build and kernel-replay its Lean proofs."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.stage29.check_all import experiments, lean

CASES = ('rates', 'trajectory', 'market', 'decoder', 'epoch', 'catalog', 'alternative', 'funding')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--record', type=Path)
    options = parser.parse_args()
    report = lean(options.lake, HERE, 'Stage31Audit') if options.lean else experiments(HERE, CASES)
    if options.record:
        options.record.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
