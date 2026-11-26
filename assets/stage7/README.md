# LP structure research — Stage 7

Date: 2026-11-26. Original manuscript pinned to
`openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`.

Start with `lp_structure7_2026_11_26.md` (Chinese). The report explains the
new mathematical results, exact counterexamples, algorithmic implications,
remaining proof obligations, and primary sources. The Stage 6 report and
prototypes are retained as context and dependencies.

## New results

* An LP-specific, basis-compatible reciprocal scaling can be reconstructed
  from visited cofactor rows and the short answer using positive multiplicative
  difference constraints. The added arithmetic work is O(N^3), and rational
  heights are polynomial in the full input length. This is not a total LP bound.
* At a fixed price and fixed expert wealths, the maximum-flow deficit equals
  the minimum one-norm subgradient residual and the maximum unit-infinity-norm
  instantaneous descent rate. Signed threshold layers give an exact coarea
  formula and a bisubmodular directional function.
* A steepest step confined to its first affine segment preserves all minimum
  residual subgradients. Constant-residual phases share one supporting face
  and retain the positive-mass options of an initial certificate allocation.
  Exact full-ray minimization does not preserve this monotonicity; an explicit
  three-expert counterexample is included.
* Realizable matrices with identical minor signs can fail the original
  common-lift interface. Pairwise-compatible circuit charts need not admit a
  common scaling. Finite graph compatibility has an exact cycle-defect criterion.
* A classical order-type representation lower bound helps delimit overly
  strong global-short-realization goals. It is not an LP runtime lower bound.

## Files

* `lean/`: cumulative pinned Lean project, 24 modules and 319 named theorems.
* `notes/stage7/cone_transport.md`: constructive scaling, sign/orientation,
  bit heights, exact certificate transport, and visibility counterexamples.
* `notes/stage7/market_directions.md`: flow-residual identity, coarea,
  bisubmodularity, objective-gap certificates, update theorems, and counterexample.
* `notes/stage7/plucker_lift.md`: anchored common lift, genuine matrix examples,
  arbitrary odd-cycle family, and finite comparison-graph compatibility.
* `notes/stage7/representation_barrier.md`: scope of the classical order-type
  bound and the distinction between full representation and needed LP semantics.
* `notes/stage7/recover_scaling.py`: four exact rational scaling checks.
* `notes/stage7/market_directions_checks.py`: exact finite-market certificate
  and update checks; imports the retained Stage 6 market prototype.
* `notes/stage7/market_directions_checks.json`: actual finite check results.
* `notes/stage7/verification_summary.json`: root's unified validation record.
* `source_manifest.json`: original manuscript URLs and hashes; source text is
  not copied into the archive.
* `MANIFEST.json`: SHA-256 and byte counts for every other archived file.

## Reproduce

The Python programs use only the Python 3 standard library:

```sh
python3 notes/stage7/recover_scaling.py
python3 notes/stage7/market_directions_checks.py
```

Install the toolchain in `lean/lean-toolchain`. From `lean/`, obtain the
mathlib caches and build:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Alternatively, from the archive root run `python3 audit_lean_project.py` with
Lean and Lake on PATH. This regenerates the complete theorem inventory,
builds the project, and individually audits every named theorem. Initial
dependency installation needs network access and several GB of cache space;
the compiler, dependencies, and caches are not bundled.

## Verified scope

Actual unified `lake build` and `lake env lean Audit.lean` both exited 0 with
Lean 4.34.1 and mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
All 319 named declarations were individually checked. Only `propext`,
`Classical.choice`, and `Quot.sound` occurred; no `sorryAx` occurred.

This iteration adds 40 declarations: 16 in `ConeTransport`, 13 in
`MarketDirections`, and 11 in `ProjectiveInvariant`. The retained 279 declarations
have the same scope as in Stage 6.

The collection is not an end-to-end implementation or Lean proof of a modified
strongly polynomial LP algorithm. It does not assert a new overall exponent.
The report distinguishes complete handwritten arguments from formally checked
interfaces. In particular, the cofactor block argument, dynamic-programming
implementation and bit-height analysis, max-flow/min-cut algorithm, implicit
expert engine, threshold sorting, and full global progress proof are not all
formalized. The Lean interface assumptions are explicit, and no unproved
whole-algorithm result is introduced as an axiom.

Finite Fraction checks supplement the proofs; they do not establish universal
theorems or a global complexity bound.
