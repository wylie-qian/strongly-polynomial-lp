"""Replay Stage35 exact certificates, or independently compile and replay Lean."""

import argparse
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.stage29.check_all import experiments
from research.stage35.lean_verify import verify


CASES = ('fanout_tightening', 'selector_checks', 'original_sign_panel')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--record', type=Path)
    options = parser.parse_args()
    result = verify(options.lake) if options.lean else experiments(HERE, CASES)
    if options.record:
        options.record.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
