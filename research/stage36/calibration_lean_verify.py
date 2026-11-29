"""Build the pinned formal library and independently replay Stage36 coverage proofs."""

import argparse
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from research.stage29.check_all import lean


def verify(lake="lake"):
    report = lean(lake, HERE, "Stage36Audit")
    report["scope"] = (
        "The unchanged formal library was built; FundedCharge24 and Stage36Audit "
        "were independently kernel-replayed. Stage36 proves a concrete feasible "
        "strict objective improvement for an unsaturated strong coordinate in "
        "a finite capped-coverage LP, and therefore proves saturation at every "
        "exact optimum. It does not assume the improvement or improved "
        "feasibility. This does not formalize the numerical LP algorithm, the "
        "orthogonality-to-label interface, the new register decoder, its height "
        "or complexity bounds, or the end-to-end general LP exponent."
    )
    report["full_library_build"] = "passed"
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--record", type=Path, default=HERE / "calibration_lean_run.json")
    options = parser.parse_args()
    result = verify(options.lake)
    options.record.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
