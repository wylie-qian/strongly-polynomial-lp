"""Replay the exact Stage37 suites and validate the compiled Lean evidence.

Use --lean for a fresh full build and independent kernel replay.  The
default exact run checks the hashes of that recorded build; it does not
misreport a source-hash audit as a new Lean compilation.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASELINE = "81335fc51b199fd8709dd3b2aee9820f74ff749d"
CASES = ("signed", "signed_fixtures", "dispatch", "entropy", "support_transport", "rates")
sys.path.insert(0, str(ROOT))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command):
    answer = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if answer.returncode:
        raise RuntimeError(f"{command!r} failed\n{answer.stdout}")
    return answer.stdout


def lean_record():
    record = json.loads((HERE / "lean_run.json").read_text())
    assert record["baseline_commit"] == BASELINE
    assert record["formal_library_tree"] == "1409b220ff3c26cce0882361078a5fdaacad73d5"
    assert record["compiled_only"] is False
    assert record["full_library_build"] == "Build completed successfully (3461 jobs)."
    assert record["kernel_replays"] == ["replaying LPBounds.FundedCharge24",
                                        "replaying Stage36Audit", "replaying Stage37Audit"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, item in record["modules"].items():
        source = ROOT / item["source"]
        assert digest(source) == item["source_sha256"]
        text = source.read_text()
        assert not re.search(r"^\s*(axiom|sorry|admit)\b", text, re.M)
        expected = set(re.findall(r"^theorem (\w+)", text, re.M))
        seen = set()
        for trace in item["axioms"]:
            match = re.fullmatch(rf"'{name}\.(\w+)' depends on axioms: \[([^]]*)\]", trace)
            assert match and set(match[2].split(", ")) <= allowed
            seen.add(match[1])
        assert seen == expected and len(seen) == item["theorem_count"]
    assert record["modules"]["Stage37Audit"]["theorem_count"] == 7
    return {"record": "research/stage37/lean_run.json",
            "record_sha256": digest(HERE / "lean_run.json"),
            "new_theorems": 7,
            "mode": "Validate source hashes and the earlier actual full build/kernel record; no new compilation in this default run"}


def checks():
    results = {}
    for name in CASES:
        source, output = HERE / (name + ".py"), HERE / (name + ".json")
        before = digest(source)
        command = [sys.executable, "-B", str(source)]
        if name in ("entropy", "support_transport"):
            command += ["--record", str(output)]
        stdout = run(command)
        summary = json.loads(stdout)
        assert before == digest(source)
        record = json.loads(output.read_text())
        results[name] = {"source_sha256": before,
                         "record_sha256": digest(output),
                         "record_path": str(output.relative_to(ROOT)),
                         "stdout_is_valid_json": isinstance(summary, dict),
                         "record_is_valid_json": isinstance(record, dict)}
        print(f"Passed {name}", flush=True)
    lean = lean_record()
    # The previous stages are historical evidence and remain byte-for-byte
    # unchanged; only the new directory and the project index are allowed.
    run(["git", "diff", "--exit-code", BASELINE, "--", ".",
         ":(exclude)README.md", ":(exclude)research/stage37"])
    rates = json.loads((HERE / "rates.json").read_text())
    assert rates["general"]["mixed"]["total"] == "41.223940983"
    assert rates["general"]["market_bits"]["total"] == "42.223940983"
    assert all(v["proved_improvement_this_round"] == "0.000000000"
               for v in rates["general"].values())
    return {"utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "baseline_commit": BASELINE,
            "exact_suites": results, "lean_evidence": lean,
            "prior_stages_unchanged": True,
            "general_exponent_lowered_this_round": False,
            "general_30_proved": False,
            "scope": "Exact local certificates, market/transport identities, reference calibration, and unchanged general rate ledger. No new four-class hard full-solver history is claimed."}


def summary(report):
    # The summary records all deliverables except itself.  This avoids a
    # circular manifest and includes the exact-run record when it exists.
    files = [ROOT / "README.md"] + [p for p in sorted(HERE.iterdir()) if p.is_file()
                                   and p.name != "verification_summary.json"]
    return {"baseline_commit": BASELINE,
            "exact_suites_passed": list(report["exact_suites"]),
            "lean_new_theorems": report["lean_evidence"]["new_theorems"],
            "lean_build_and_replay_record_matches_sources": True,
            "general_exponent_lowered_this_round": False,
            "source_and_record_sha256": {str(p.relative_to(ROOT)): digest(p) for p in files},
            "scope": report["scope"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--record", type=Path)
    options = parser.parse_args()
    if options.lean:
        from research.stage37.lean_verify import verify
        result = verify(options.lake)
        path = options.record or HERE / "lean_run.json"
        path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    else:
        result = checks()
        path = options.record or HERE / "checks.json"
        path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
        (HERE / "verification_summary.json").write_text(
            json.dumps(summary(result), ensure_ascii=False, indent=2, sort_keys=True) + "\n")
