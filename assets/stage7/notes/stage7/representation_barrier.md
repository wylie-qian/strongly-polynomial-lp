# Representation is stronger than the required LP semantics

Date: 2026-11-26. This is a structural analysis, not a new complexity lower bound for LP.

## 1. A classical obstruction to one globally short geometric replacement

Goodman, Pollack, and Sturmfels, *Coordinate representation of order types
requires exponential storage*, STOC 1989, pp. 405–410,
https://doi.org/10.1145/73007.73046, prove doubly exponential upper and lower
bounds on the smallest integer grid needed to realize planar order types.
The publisher's abstract explicitly states the lower bound for configurations
in general position. Bibliographic confirmation is also on the author's page:
https://math.berkeley.edu/~bernd/articles.html.

In particular, an unconditional proposed preprocessing step of the following
form is impossible:

> Replace every planar rational point configuration by rational coordinates
> whose bit lengths are polynomial in the number of points, while preserving
> the orientation of every triple.

Here is the elementary passage from the integer-grid lower bound to rational
encoding. If all 2n coordinate numerators and positive denominators have at
most B bits, the product Q of all denominators has at most 2nB bits. Multiplying
all coordinates by Q yields integer coordinates of magnitude at most
2^((2n+1)B). Translation fits them in a grid of side at most
2^((2n+1)B+1). Translation and positive uniform scaling preserve every triple
orientation. Consequently, a family requiring grid side 2^(2^(Omega(n)))
requires B >= (2^(Omega(n))-1)/(2n+1), which is exponential in n. This
clearing-denominators argument is ours; the grid lower bound is the cited
classical theorem.

The triple orientations are precisely the signs of the 3 by 3 minors of the
homogeneous point matrix with columns (x_i,y_i,1). Thus even at fixed rank,
preserving the full signed-minor geometry in one explicit short affine
realization is too strong. The stated reduction uses homogeneous matrices in
this affine format; no additional arbitrary-projective-realization theorem is
being assumed here.

## 2. What this does and does not imply for the current paper

The OpenAI manuscript's compression theorem does **not** output one short
matrix whose minors reproduce the whole original oriented matroid. It supplies
short abstract proxies for logarithms of magnitudes of nonzero minors, keeps
actual signs/zeros separately, and proves a querywise common lift back to the
original input. A returned short matrix B is an approximation at the current
query. The hidden exact scaled basis and the short approximate matrix are
different objects. Therefore the classical representation obstruction does
not contradict that construction.

The obstruction does not apply to:

* a short, implicit oracle for only the comparisons actually needed;
* a sequence of query-dependent approximate charts;
* a representation which preserves only the relevant nonnegative circuits
  or the target coordinate's side;
* an exact matrix whose bit length is polynomial in the original input bit
  length, as opposed to polynomial in dimension alone.

In particular, the constructive local scaling in `cone_transport.md` does
not violate the lower bound: its scale factors and exact basis may retain
the input's numerical information. Its arithmetic-operation bound is
dimension polynomial; its bit bound is polynomial in the full input length.

## 3. Distinct information levels

There are several different requirements, and none should silently replace
another in a proof:

1. **Internal realizability.** The proposed minors/circuits come from some
   matrix. Pluecker identities concern this internal compatibility.
2. **Input-anchored local geometry.** At the prices in question, the relevant
   normalized ratios can be approximated by one positive scaling of the
   given input. Local Pluecker consistency alone does not give this.
3. **History-wide semantics.** The labels across an uninterrupted run have
   one fixed collection of circuit demands. This is what the original price
   theorem consumes; separately compatible answers do not establish it.
4. **Certificate semantics.** The target has a nonnegative witness on one
   side, and eventually an exact witness can be recovered. This is the actual
   LP goal and is weaker than full geometric preservation.

These are not claimed to form a simple total implication chain. For example,
the exact input matrix already preserves full geometry but can have arbitrarily
large numerical encoding; a short approximate chart can answer robust queries
without preserving the entire oriented matroid. The distinctions separate
what an algorithm must preserve from how it chooses to represent it.

## 4. A smaller target for replacing common lift

The natural research question is not whether every abstract short proxy can
be made into a globally short matrix. It is whether the LP-specific search can
use a **small persistent collection of exact witness or obstruction records**
whose correctness survives chart changes.

For any proposed replacement, two concrete obligations remain:

* **Completeness / separation:** if the records are insufficient to determine
  the target side, produce a violated relevant record in dimension-polynomial
  arithmetic work without solving the original LP inside this step.
* **Progress:** adding or updating that record must reduce a finite combinatorial
  measure, or improve an explicitly quantified potential with a dimension-only
  bound on the number of phases.

The local scaling theorem addresses how an already exact certificate can be
transported. The cycle-defect theorem identifies when finitely many ratio
records can share a coordinate potential. Neither theorem by itself supplies
the two obligations above.

## 5. Relation to lower bounds

The order-type theorem is a lower bound on a particular **representation
requirement**, not on the arithmetic complexity of linear programming. The
small counterexamples in the other Stage 7 notes refute specified inference
rules and update claims. They are also not superpolynomial LP lower bounds.
No new general lower bound for strongly polynomial LP is asserted in this
iteration.

## Verification scope

The rational clearing-denominators argument is a handwritten proof. The
classical order-type lower bound is cited, not reproved in Lean. The present
note does not add a formal axiom to the Lean project.
