# Chapter 3 · Ordered pencils

The [two-direction degree theorem](Lean/PencilTwist/Conclude.lean) proves that the geometric degree d₀₀ of the actual 31-coordinate mixed map H is even. The proof retains both first directions and the mixed column. It leaves the parity of the original ordered degree N open.

## Checked results

| Source | Verified statement |
|---|---|
| [Original coordinates](Lean/BQuarterActualLink/OriginalDegree.lean) | The function-field degree of F equals the original ordered degree N. |
| [Specializations](Lean/PencilJac/Physical.lean) | Expand the 31-input polynomial circuit, then keep the exact terms selected by each direction. The [four-column form](Lean/StagesB/Short.lean) keeps the mixed term. |
| [Three Jacobians](Lean/BReflection/ThreeMapDominance.lean) | The same integer matrices give the rational partial derivatives and the residues 22, 41 and 71 modulo 101. A [characteristic-zero independence criterion](Lean/PencilJac/Criterion.lean) gives algebraic independence of all three output families. |
| [Twisted family](Lean/PencilTwist/Degree.lean) | Simultaneous splitting in a quadratic extension gives a bijection on the two geometric fibers, preserving d₀₀. |
| [Nine target slots](Lean/PencilTwist/Upper.lean) | The equality in Section 3.4 follows in the original mixed map after the two leading coefficients vanish. The [translated identity](Lean/PencilTwist/Equation.lean) supplies it in rational coordinates. |
| [Anisotropy](Lean/PencilTwist/Parameters.lean) | The form 10D − 3q and both binary subforms remain anisotropic over purely transcendental fields and all finite extensions of odd degree. The proof uses a [norm identity](Lean/PencilTwist/NormPair.lean) to transfer the obstruction. |
| [Specialization at infinity](Lean/PencilTwist/Descent.lean) | For any chosen independent label in a field of odd degree, an [actual place](Lean/PencilTwist/Place.lean) gives odd pole order. The other labels retain their independence and odd residual degree. |
| [Three comparisons](Lean/PencilTwist/Conclude.lean) | The comparisons at A and b in the residue field exclude cancellation at [the pole of C](Lean/PencilTwist/FinalPole.lean). The conclusion is `Even (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31))`. |
| [Constant chart 24](Lean/SecondFiniteConstantNeitherSplit.lean) | The two original residual equations imply one of two pivot alternatives, retaining the additional polynomial equation on each branch. This only splits the chart. |
| [Excluding a pole of x](Lean/SecondOriginalPoleBounds.lean) | Under the three row estimates, the corrected sum bounds the absolute value of u by max(1, &#124;x&#124;)³. At a pole of x, the second row would have a unique largest term. The conclusion includes integrality of x and u and the bound on xs. |
| [Guarded rational specialization](Lean/FirstSpecialize.lean) | A solution over an odd-degree extension of the independent label field can be specialized to an odd-degree number field without losing any of the finite list of nonzero guards. At an auxiliary prime the reduction argument must still justify integrality or choose a scale. |
| [System 19](Lean/FirstUpper019.lean) | The first five original packed rows of the tied chart in characteristic 31 are equivalent to triangular equations. When xD is nonzero they determine u, s, r and c. The two other cases retain the equations at D = 0 and x = 0. The [input verifier](replay.py) decodes all eleven rows and compares all 1,305 terms to the archive. This does not certify a unit ideal. |
| [All eleven rows](Lean/FirstReduce019.lean) | Each branch retains the six lower equations and reconstructs the original tuple. A maximal ideal argument identifies the absence of solutions over all extension fields with the original unit-ideal claim. Ruling out the three branches remains open. |
| [A nonzero pivot](Lean/FirstBoundary019.lean) | If all three lower quadratic coefficients vanish, a permutation of the two packed formats and two changes of generators recover system 000. Its verified unit ideal rules out this locus over every extension field. |
| [Removing the final parameter t](Lean/FirstEliminant019.lean) | Translate c by 7At. Divide the six low equations by a nonzero quadratic, retain all affine remainders and test their common root. When every slope vanishes the criterion retains the discriminant. The result is equivalent to the original unit-ideal claim and leaves the reduced equations to exclude. |
| [The open set of 019](Lean/FirstOpen019.lean) | On xD ≠ 0 all eleven original equations have a simultaneous solution if and only if the five-coordinate test has a solution. The equivalence holds over every extension field. The criterion for the unit ideal also requires exclusion of both exceptional hyperplanes. |
| [At most four coordinates](Lean/FirstFour019.lean) | When f is nonzero, the first relation determines v. At f = 0 it determines h if its coefficient is nonzero. If both vanish, d = 15x + 20 and x² = 3 in characteristic 31. These three cases retain the six lower equations through the affine remainder test. No absence of solutions is asserted here. |
| [Three-parameter test for 019](Lean/FirstSliceGCD019.lean) | Over any algebraically closed field of characteristic 31, the open case xD ≠ 0 is equivalent to a univariate divisibility test on one three-parameter family and two smaller families. The [six original rows](Lean/FirstSlice019.lean) are cleared with the third power of D, and the [minors and resultants](Lean/FirstSliceMinors019.lean) supply the test polynomials. The case passes when x is nonzero and the common divisor g fails to divide the denominator raised to degree(g) + 1. Universal divisibility is still required to exclude these solutions. |
| [Fixed matrix for 019](Lean/FirstSliceMatrix019.lean) | The remaining test uses 15 polynomials of degree at most 58. For each of the three families it compares the rank of a 118 by 900 coefficient matrix with the rank after appending the coefficients of D⁵⁹. The [degree bound](Lean/FirstSliceDegree019.lean) and [bounded polynomial representation](Lean/FirstSliceBezout019.lean) include degenerate inputs. The universal rank comparison is still open. |
| [Two-parameter criterion](Lean/FirstSliceUnit019.lean) | For the ideal to contain 1 it is necessary and sufficient to exclude the three hyperplanes x = 0, D = 0 and f = 0 and to satisfy the [Smith form conditions](Lean/FirstSlicePair019.lean) over K[d] for every nonzero pair (x,f) in an algebraically closed field K of characteristic 31. These exclusions and the uniform condition need proofs. |
| [Polynomial certificates for a fixed pair](Lean/FirstSliceVerify019.lean) | Write M for the matrix and t for its target column. For each nonzero pair (x,f), the test for every d is equivalent to a nonzero q and polynomial vectors v,w satisfying Mv = qt and componentwise divisibility of (t − Mw)^(deg q + 1) by q. The bound on the degree of each entry of w is max(0, deg q − 1). Constructing these data uniformly remains open. |
| [Single-field test](Lean/FirstGeometric019.lean) | An algebraically closed field of characteristic 31 suffices for the unit test. On an odd finite extension the corner with x² = 3 is impossible, while the discriminant condition must be retained. |
| [Tied ninth and tenth terms](Lean/FirstBalancedConic.lean) | The residual conic 5(3P² + Q²) = 759 is insoluble over any odd-degree extension of the field generated by independent labels. The proof uses integer descent at 5, specialization, and a norm of a pair. |
| [Local length](Lean/SixthPacketLength.lean) | The two quadratic initial forms force the cube of the maximal ideal to vanish in the stipulated special fiber. Four coefficients suffice, including for a nonreduced algebra. [Adic lifting](Lean/SixthPacketLift.lean) preserves the four generators. Four distinct maps out of the resulting [generic algebra](Lean/SixthPacketExhaustion.lean) exhaust all its field-valued points. |
| [Quadratic displacement](Lean/SecondOriginalValuation.lean) | Assuming the exceptional scale bounds of Section 3.7, the coefficient J + 5bf has the same absolute value as f. Adding 5b times the first row to the third gives &#124;u&#124; ≤ 1 and &#124;xs&#124; ≤ &#124;f&#124;. |
| [Original samples](Lean/OrderedSample.lean) | The two centered slot pairs give the listed division coefficients, the errors −2 and 3 and the regular Jacobian residues 99 and 50 modulo 101. The unrestricted image contains an open set on which both errors are nonzero for every inverse. The implication for d(6) assumes an odd ordered degree. |
| [First reflection](Lean/FirstRank/Physical.lean) | The fifteen original odd outputs give the full homogeneous kernel system. The [smaller](Lean/FirstRank/MiddleRank.lean) and [constant](Lean/FirstRank/LastRank.lean) charts have a nontrivial polynomial relation on their sixteen parameters. |
| [Largest kernel chart](Lean/FirstRank/WideRank.lean) | Adjoin an independent scalar and retain thirteen slice differences and three free readouts. A valuation subring missing any one of the independent targets would give a nonzero projective solution to the three homogeneous forms. |
| [Macaulay matrix](Lean/FirstRank/Macaulay.lean) | All 619 degree-29 multiples in 465 monomials are checked including their integer coefficients. A left inverse modulo 101 lifts to injectivity in characteristic zero. The [degree-seven](Lean/FirstRank/Residual7.lean), [degree-eleven](Lean/FirstRank/Residual11.lean) and [degree-thirteen](Lean/FirstRank/Residual13.lean) equations come from the physical rows. |
| [Division by the first parameter](Lean/FirstRank/DVR.lean) | Over the sixteen independent fixed labels, the true odd coordinates of a finite fixed center are all divisible by the parameter in the given discrete valuation ring. |
| [Constant chart 18](Lean/SecondFiniteConstantChart18.lean) | At this chart normalization, the pivot equations permit coordinate recovery. With the additional residual constraint, the original label family cannot be algebraically independent. |
| [Projection](Lean/SecondFiniteLostProjection.lean) | For both Boolean choices of each mask the lift recovers the full labels, their masked values and the fields used in the reduction. |
| [Projected rows](Lean/SecondFiniteLostProjectionRows.lean) | Evaluation agrees when the cut coordinates are removed or the appropriate projected row is used. |
| [Coordinates](Lean/SecondFiniteLostProjectionCoordinates.lean) | The lifted coordinates agree with the physical normalization. The shift of each leading entry retains its factor 3/8 and the two additional scalar slots. |

Each local result keeps its chart hypotheses explicit. The exact finite-field ideal certificates in [Finite](../Finite) and the remaining physical pole analysis have separate scopes.

## Records and reproduction

An additional 26 source files in this closure come from [Finite](../Finite). Their exact object and source hashes are checked in both packages.

The [manifest](Evidence/manifest.json) names 324 endpoints and links 345 project modules to their import graphs, source hashes and object hashes. The [declaration audits](Evidence/Audits) check 15,329 module entries across 271 modules from this chapter and its finite systems and 4 shared evaluators from [Shift](../Shift). Dependencies on axioms are confined to `propext`, `Classical.choice` and `Quot.sound`.

The [first reflection log](Evidence/Audits/FirstDVRPlain.txt) includes 101 entries for fourteen automatically generated row equations. Different importing modules can generate the same name. Each occurrence must match a separate axiom printout. Such repeated names are ineligible as named endpoints.

The [independent replay transcripts](Evidence/Kernels) cover 195 modules. Earlier records cover 15 modules with [prior transcripts](Evidence/Prior), 4 checked Shift modules, 61 earlier project modules and 70 shared library modules. The receipts identify exact sources and objects. The optional clean rebuild checks the entire closure independently.

The 26 modules linked from [Finite](../Finite) retain their checked sources and objects. Their audit and replay transcripts are included here to document the full dependency chain. These cases contribute no additional completed systems.

34 internal modules use [dependency-ordered kernel replay](Evidence/GraphReplay.lean). The initial environment at trust zero imports only external dependencies. Each named object is matched by path, checked for single-file serialization, and replayed through Lean.Kernel.Environment.replay before any of its dependents. The driver rejects a target hidden in an external dependency.

27 modules use the [sequential driver](Evidence/ExactReplayGroup.lean). For each named object it verifies the resolved path and calls LeanChecker.replayFromImports. A group is accepted only when all two to four checks pass and their ordered transcript matches.

20 modules use [the single-module driver](Evidence/ExactReplay.lean). It checks the resolved object path before invoking LeanChecker.replayFromImports. The remaining 114 replays use the leanchecker executable with its verbose flag.

Run these commands from the repository root with Python 3.10 or later. The first two require only the standard library.

```sh
python -B MonographV2/Chapter03/replay.py
python -B MonographV2/Chapter03/test_replay.py
python -B MonographV2/Chapter03/replay.py --build
```

The optional clean rebuild uses Lean 4.37.1 and [the locked dependency checkouts](../../StructureCompetition/Lean/lake-manifest.json). Add `--packages PATH` for packages stored elsewhere. It checks all modules in the import closure with one Lean process at a time, trust level zero, warnings as errors and both implicit-variable options disabled. It repeats all axiom inspections and runs `leanchecker -v` on the rebuilt project modules. Generated objects stay in a temporary directory.
