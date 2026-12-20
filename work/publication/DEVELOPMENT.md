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

## Version 14 computations

[Parameter tables](../tests/parameter_tables.py) · [Independent tests](../tests/check_parameter_tables.py) · [Results](../tests/parameter-tables.txt)

Three counts suffice for testing the default region of a parameter table once the change set is extendible. An early candidate for a forbidden triple, (1, 3, 5) at cap 5, is feasible. A balanced private exit contributes one to each count after the first offset. The triple (3, 5, 9) at cap 9 instead forces fourth count at least 13. The tests cover all four-corner profiles for up to six private bits and compare the default-region reduction with all 65,536 truth tables on four parameter bits.

## Version 14 · Joint changes and the least fourth count

[Paper](../../output/versions/triples-v14.pdf) · [Source](../../output/versions/triples-v14.tex)

Sections 6.4 to 6.7 show that retaining any prescribed parameter set in the default region of an affine decision list reduces to subsets of size at most three. On the public plane the least possible fourth count is determined by a recursion with at most 27 triples per level. This yields polynomial-time decision and elimination for explicit parameter tables, and a sharp description of the caps where the universal default test suffices. The new proofs in this edition are mathematical arguments. Appendix E distinguishes them from the previously checked Lean theorems.

## Version 15 formalization

[Clean replay](../replay15/) · [Axiom report](../replay15/proof-log.txt)

Five new modules recover a realizing two-state machine from every abstract count form. They establish the forced-corner obstruction in all dimensions, construct the opposite bound and verify the universal cap criterion for raw affine-query machines. The source-only replay of all 21 modules (3,279 lines) completed with warnings treated as errors. These additional proofs cover the numerical completion theorem. The reduction of arbitrary parameter sets to triples is still an ordinary proof.

## Version 15 · The formal plane theorem

[Paper](../../output/versions/corners-v15.pdf) · [Source](../../output/versions/corners-v15.tex)

Appendix E records the precise dependencies of the formal cap theorem and separates it from the additional mathematical arguments in Section 6. The next problem is to distinguish using one modulus from using one occurrence in the variational problem. A candidate reduction splits any mixed cover according to its relative densities on the target class. This suggests a third term at the small-parameter endpoint.

## Version 16 · The cost of restricting covers

[Paper](../../output/versions/multiplicities-v16.pdf) · [Source](../../output/versions/multiplicities-v16.tex) · [Coefficient enclosures](../tests/third.txt) · [Integer arithmetic](../tests/verify_third.py)

A fractional splitting argument reduces arbitrary lists to repeated equal moduli. Theorem 20.2 shows that using one occurrence changes the third term at zero. A complementary price enforces the old assignment on an initial interval of targets. On the tail, an envelope of straight lines selects the best number of copies. The analytic estimates and the resulting coefficient inequalities are ordinary proofs. No claim of a resolution of P versus NP is made.

## Version 17 · The length transition

[Paper](../../output/versions/length-v17.pdf) · [Source](../../output/versions/length-v17.tex) · [Checks](../tests/check_multiplicities.py) · [Run](../tests/multiplicities.txt)

Section 21 identifies the leading loss for a growing length budget. A repeated list of length ij can be replaced by i−1 copies of one label and j copies of a second one if the price at the smaller target permits the transfer. The obstruction comes from prime multiples. Separating isolated multiples fixes the constant in the asymptotic. Only ordinary mathematical proofs are claimed for this section. The exact calculations include 59,962 intervals and 39,674 pairs.

## Version 18 · The first mixed list

[Paper](../../output/versions/three-v18.pdf) · [Source](../../output/versions/three-v18.tex) · [Checks](../tests/check_three.py) · [Run](../tests/three.txt)

Section 22 finds the coefficient 739/1152 after normalization by the factor A³. A cover of induced moduli (2, 4, 4) consumes one eighth of the available target mass at half the principal position. Its contribution must be adjusted for the fact that the weighted measure is four times as large there. This recovers exactly three quarters of the improvement from three equal entries to four. The nonconvex optimal price has a negative slope change at 12/5. The proof and the independent rational checks include denominators in the original ratios.

## Version 19 · Sharp prices for every fixed cover length

[Full manuscript, 96 pages](../../output/versions/duality-v19.pdf) · [Single-file source](../../output/versions/duality-v19.tex) · [Certificates](../tests/cover_prices.py) · [Rational LP](../tests/price_grid.py) · [Results](../tests/cover-prices.txt)

The starting point was version 18 at `a12220b42841a46e58ed5977bc1e9b9ac036145d`. Sections 2–22 and their proofs are retained. The abstract, guide, outline, questions and Appendix E are updated. Section 23 starts on page 82.

* Theorems 23.1 and 23.2 identify the exact third coefficient for every fixed length cap. A finite family of dilation constraints has a minimizing measurable price and a maximizing density allocation. The proof clips excess loads at all preimages and realizes the allocation using multiples of the least common denominator of each profile.
* Theorem 23.3 gives an explicit rational approximation error using mean-one dilations. Corollary 23.4 derives the large-length asymptotic of the exact costs. Whether a finite rational price attains every optimum is still open at this checkpoint. The new proofs are analytic, outside Lean.
* The new verifier enumerates reduced profiles, checks a price at rational breakpoints and integrates a step allocation independently. It reproduces 739/1152. The grid constructor verifies feasible prices at lengths one through three. Run `python3 -B work/tests/price_grid.py --export 3 8` for an exact LP instance. This constructs the constraints and objective. It makes no claim about a floating-point LP solution.
* Before extending the paper we checked the original manifest, reproduced the 91-page text of version 18 with three pdfLaTeX passes, and compared the output of `check_three.py`, `check_multiplicities.py`, `check_parameter_tables.py`, `verify_third.py` and `check_residues.py` with their archived logs. All five matched byte for byte. The 21 selected modules replayed from source in a clean folder with Lean 4.19.0 and warnings as errors. The axiom report matched `work/replay15/proof-log.txt`. These checks do not certify the entire prior manuscript or external results.

## Version 20 · When an optimal price must increase

[Full manuscript, 102 pages](../../output/versions/prices-v20.pdf) · [Single-file source](../../output/versions/prices-v20.tex) · [Data](../tests/price-certificates.json) · [Exact checks](../tests/check_prices.py) · [Packing](../tests/pack_prices.py) · [Run](../tests/price-checks.txt)

* This edition extends version 19 at `f8391d2d427301e773852d7005b50938f2d25f43`. Section 24 begins on page 86 and Appendix F on page 100. The [continuity check](check_cumulative.py) compares the entire body from Section 2 through the last research section and locates all earlier result and proof environments in order. This check covers 82 explicit proof environments from version 19.
* Lemma 24.1 constructs a rational, piecewise affine feasible price for every fixed length. Theorem 24.2 bounds its distance to competitors in terms of excess cost under a load condition. The construction alone does not establish optimality. Lemma 24.3 proves the divisor bound of Simpson used for the enumeration. Proposition 24.4 gives a hand proof of the optimum 2969/4608 at length four.
* Theorem 24.5 uses exact computer-assisted certificates through length ten. At seven entries monotonicity first costs a positive amount, at least 10⁻⁹. A check that assumed the positive set was always an interval had to be revised. At ten entries a zero interval is followed by a second positive component. The code verifies the internal gap, tests the original denominators and checks all selected intervals. No extrapolation to longer lists or Lean verification of the price calculations is claimed.
* From `work/tests`, run `python3 -B find_prices.py 4 10` to regenerate the JSON on standard output. The discovery step uses divisibility chains. The verifier `python3 -B check_prices.py` allows all irredundant covers. At length ten it retains 1,084,845 candidate lists after the preliminary filters and rules out 949 by residue search. The slower `--direct` option reproduces the exclusions without the prime-fiber prefilter. Run `python3 -B pack_prices.py` to reconstruct the allocations and integrate the primal objective. Its 6,133 rows for length ten give the same fraction as the dual calculation. The two verifiers' outputs in order form the archived log.
* The PDF was built twice from source with identical bytes. The first draft of the contents spilled the last appendix title onto a separate page. Local spacing in the contents was adjusted without shortening the article.
