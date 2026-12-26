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
| [Local length](Lean/SixthPacketLength.lean) | The two quadratic initial forms force the cube of the maximal ideal to vanish in the stipulated special fiber. Four coefficients suffice, including for a nonreduced algebra. [Adic lifting](Lean/SixthPacketLift.lean) preserves the four generators. Four distinct maps out of the resulting [generic algebra](Lean/SixthPacketExhaustion.lean) exhaust all its field-valued points. |
| [Quadratic displacement](Lean/SecondOriginalValuation.lean) | Assuming the exceptional scale bounds of Section 3.7, the coefficient J + 5bf has the same absolute value as f. Adding 5b times the first row to the third gives &#124;u&#124; ≤ 1 and &#124;xs&#124; ≤ &#124;f&#124;. |
| [Original samples](Lean/OrderedSample.lean) | The two centered slot pairs give the listed division coefficients, the errors −2 and 3 and the regular Jacobian residues 99 and 50 modulo 101. The unrestricted image contains an open set on which both errors are nonzero for every inverse. The implication for d(6) assumes an odd ordered degree. |
| [Constant chart 18](Lean/SecondFiniteConstantChart18.lean) | At this chart normalization, the pivot equations permit coordinate recovery. With the additional residual constraint, the original label family cannot be algebraically independent. |
| [Projection](Lean/SecondFiniteLostProjection.lean) | For both Boolean choices of each mask the lift recovers the full labels, their masked values and the fields used in the reduction. |
| [Projected rows](Lean/SecondFiniteLostProjectionRows.lean) | Evaluation agrees when the cut coordinates are removed or the appropriate projected row is used. |
| [Coordinates](Lean/SecondFiniteLostProjectionCoordinates.lean) | The lifted coordinates agree with the physical normalization. The shift of each leading entry retains its factor 3/8 and the two additional scalar slots. |

The last four results use the chart hypotheses stated in the Lean files. The exact finite-field ideal certificates in [Finite](../Finite) and the remaining physical pole analysis have separate scopes.

## Records and reproduction

The [manifest](Evidence/manifest.json) names 102 endpoints and links 231 project modules to their import graphs, source hashes and object hashes. The [declaration audits](Evidence/Audits) check 4,363 declarations across 157 modules from this chapter and its finite systems and 4 shared evaluators from [Shift](../Shift). Dependencies on axioms are confined to `propext`, `Classical.choice` and `Quot.sound`.

The [new independent replays](Evidence/Kernels) cover 85 modules. Earlier records cover 12 modules with [prior transcripts](Evidence/Prior), 4 checked Shift modules, 60 earlier project modules and 70 shared library modules. The receipts identify exact sources and objects. The optional clean rebuild checks the entire closure independently.

9 modules use [the single-module driver](Evidence/ExactReplay.lean). It checks the resolved object path before invoking LeanChecker.replayFromImports. The remaining 76 new replays use the leanchecker executable with its verbose flag.

Run these commands from the repository root with Python 3.10 or later. The first two require only the standard library.

```sh
python -B MonographV2/Chapter03/replay.py
python -B MonographV2/Chapter03/test_replay.py
python -B MonographV2/Chapter03/replay.py --build
```

The optional clean rebuild uses Lean 4.37.1 and [the locked dependency checkouts](../../StructureCompetition/Lean/lake-manifest.json). Add `--packages PATH` for packages stored elsewhere. It checks all modules in the import closure with one Lean process at a time, trust level zero, warnings as errors and both implicit-variable options disabled. It repeats all axiom inspections and runs `leanchecker -v` on the rebuilt project modules. Generated objects stay in a temporary directory.
