"""Build the pinned library, compile Stage35 and replay its proofs in the kernel."""

import argparse
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from research.stage29.check_all import lean


def verify(lake="lake"):
    report = lean(lake, HERE, "Stage35Audit")
    report["baseline_commit"] = "aeb415aeeae0a5c3e3c0a038810754f0240fd0d6"
    report["scope"] = (
        "The unchanged formal library was built; FundedCharge24 and Stage35Audit "
        "were independently kernel-replayed. Stage35 proves soundness of actual "
        "finite nonnegative row certificates, including closed sets, previously "
        "certified zeros, and squared coordinates. It also proves the finite "
        "whole-band joint miss bound for a common independent menu distribution, "
        "including event containment, nonnegativity and miss antitonicity. It "
        "does not prove balanced-count convex order, a failed-subprefix hit "
        "guarantee, a bound on certificate discovery or a new general LP exponent."
    )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--record", type=Path, default=HERE / "lean_run.json")
    options = parser.parse_args()
    result = verify(options.lake)
    options.record.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
