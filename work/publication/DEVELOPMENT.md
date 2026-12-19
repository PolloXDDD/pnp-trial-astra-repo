# Research checkpoints

Versions 1 through 12 developed the state-count estimates and the characterization for a fixed predicate. See [all editions](../../output/versions/) and the [link audit](link-audit-12.txt).

## Problems from version 12 under further study

* The correction at a deterministic return has two estimates. The first excludes shared return factors from the special denominators. The second allows those factors at their full state price. A missing contribution is the cost of ordinary classes on the other residues of such a denominator. A candidate proof changes the measure on the projected classes while keeping each individual prime digit uniform. Its converse would split a deleted class according to its first mismatching return coordinate.
* The parameter-dependent predicate with an ambiguity promise has a classification for a common separating count. Without one it matters which counts a single program can realize. An extra pair of public variables can force the count to zero on a section of any exit involving the new variables. This observation suggests a test based on attainable sets of counts. The small instance with three private bits, maximum count five and requested counts one, three and five tests a possible limitation.

These are research directions. Proof status and the exact scope of the numerical checks are given in the individual manuscripts.

## Version 13 · Exact cost of shared return factors

[Paper](../../output/versions/residues-v13.pdf) · [Source](../../output/versions/residues-v13.tex) · [Rational tests](../tests/check_residues.py) · [Run](../tests/residues.txt)

Section 19 solves the fixed-return correction problem. A coupling makes all first-mismatch bounds tight. The corresponding partition supplies a matching construction. The first return budget at which the coprimality restriction strictly reduces the coefficient for sufficiently small b is 2310. For 30, the earlier upper estimate is too large.

The test enumerated 41,478 cylinder specifications on 1,172 supported pairs and checked 353,218 projected congruence inequalities in rational arithmetic. A full linear program agreed numerically on another comparison across 407 of those pairs. A preliminary test used the wrong extremum over orders. Each order gives an upper bound, so the sharp bound is their minimum. The corrected test and the independent optimization agree. The general proof is analytic, outside the Lean verification.
