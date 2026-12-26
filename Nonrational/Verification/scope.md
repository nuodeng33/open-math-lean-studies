# Firsching’s four-polytope question

**AI-assisted source review.** I compared the frozen `FormalConjectures/Arxiv/1803.05205/NonrationalFourPolytopes.lean` with the 44 Lean modules in `Nonrational/Lean/Fourteen` and traced the menu definitions into `StructureCompetition.Basic` and `MenuError`. I did not rerun Lean. Human peer review and priority assessment are outside its scope.

## Scope of the answer

**The upper-bound variant is answered affirmatively.** `ThirteenSolution.lean` lines 36–55 prove `13 ∈ vertexCounts` and use 13 to witness the upstream `firsching_four.variants.upper` at line 73. `Solution.lean` line 13 separately supplies `14 ∈ vertexCounts`. The three geometric declarations in `Basic.lean` match the frozen source verbatim. The project defines them locally and imports no upstream placeholder proofs. I found no gap in the argument for this variant.

Neither example excludes 11 or 12. The least value and `variants.lower` remain undetermined here. Upstream marks `variants.fifteen` solved. This project supplies no new proof of it. Taking the upstream background lower bound of 11 as given leaves 11, 12 and 13 as candidates.

## Why the obstruction survives relabelling

- The models use exact arithmetic with `t = (√5 − 1)/2`. A triangular five-column test proves full affine dimension. Separation of ordered pairs makes the points distinct and lets sums of incident forms expose their singletons. These are exactly the extreme points.
- In `TransferShared.lean`, `Certificate.pattern_transfer` chooses a generator in the image of each singleton under the face-poset isomorphism. If this generator lies in another image face, the nonempty intersection pulls back to a face contained in the singleton. This recovers incidence in both directions. Subtracting each real exposing functional from its maximum gives zero on the image face and strictly positive slack elsewhere on the hull. The argument needs no fixed labels, exhaustive facet list or converse from matching selected rows to isomorphic face posets.
- Seven linear implications force a positive ratio `x` with `x² + x = 1`, hence `2x + 1 = √5`. The 13-point proof uses vertex V again in the auxiliary slot d of the shared algebraic argument and checks the required incidences separately. Expansion in five independent columns cancels the real form scales, so the ratio belongs to any real subfield containing the vertex coordinates. Both `exact_field` theorems give one fixed type per size realizable over precisely those real subfields containing √5.

## Separate results and limits

`Fourteen.lean` imports `ThirteenSolution`. The following extensions are outside that import chain.

- `RankInstances` gives minimum ordinary **real** rank for entries in a real subfield, 5 when it contains √5 and 6 otherwise. The 21×13 and 20×14 tables prescribe zeros and **strictly positive** remaining entries. Arbitrary signs are outside the theorem. Prescribing only zeros would admit the zero matrix.
- The two `approximants` results give convergent rational homogeneous factors. One required zero stays positive until the limit, at zero-based entry (3,12) or (16,13), respectively. No finite stage realizes the required pattern.
- `MenuInstances` measures binary positive supports in the sup metric. Strategies allow any labelled list over the field and a separate real affine form for each test. Single-list error and Γ are zero when the field contains √5 and one otherwise. The two-list and adaptive errors always vanish. Two labellings of one rational vertex set achieve zero error by choosing a labelling per test. That choice cannot establish simultaneous realization with one labelling.

**Independent arithmetic checks.** Exact integer-pair calculations reproduced all 553 slack signs. Enumerating supporting hyperplanes through independent quadruples of the explicit rays gave exactly the 21 and 20 listed facet masks. This additional computation concerns only the displayed models. I also checked both integer corrections, the relabelling permutations and the polynomial coefficient tests.
