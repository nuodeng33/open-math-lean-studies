# Chapter 3 · Ordered pencils

This checkpoint concerns the second reflection in Section 3.7. It uses the 31 original target labels in the finite constant case. The full pole analysis and the total parity of the ordered degree are separate questions.

## Checked results

| Source | Verified statement |
|---|---|
| [Constant chart 18](Lean/SecondFiniteConstantChart18.lean) | At the indicated chart normalization, the stated pivot equations permit coordinate recovery. With the additional residual constraint, the original label family cannot be algebraically independent. |
| [Projection](Lean/SecondFiniteLostProjection.lean) | For both Boolean choices of each mask the lift recovers the full labels, their masked values and the fields used in the reduction. |
| [Projected rows](Lean/SecondFiniteLostProjectionRows.lean) | Evaluation agrees when the cut coordinates are removed or the appropriate projected row is used. |
| [Coordinates](Lean/SecondFiniteLostProjectionCoordinates.lean) | The lifted coordinates agree with the physical normalization. The shift of each leading entry retains its factor 3/8 and the two additional scalar slots. |

These results require the chart hypotheses stated in the Lean files. The exact finite-field ideal certificates in [Finite](../Finite) have a separate scope.

## Records and reproduction

The [manifest](Evidence/manifest.json) links 27 project modules to their import graphs, axiom printouts, compiled source hashes and object hashes. The [declaration audit](Evidence/Audits/SecondFirst.lean) checks 1,134 declarations, including the eight named endpoints. All dependencies on axioms belong to the standard set comprising `propext`, `Classical.choice` and `Quot.sound`.

The closure contains 23 local Lean sources and four shared evaluators from [Shift](../Shift). The [new independent replay](Evidence/Kernels/SecondFirst.txt) covers twelve modules. Four others use the same checked source and object as the shared evaluators. Eleven use exact earlier source and object hashes and [earlier transcripts](Evidence/Prior). The earlier geometry record comes from a verified bundle with a silent kernel invocation. The scalar model's successful elaboration includes a tactic suggestion from an intermediate step.

Run these commands from the repository root with Python 3.10 or later. The first two require only the standard library.

```sh
python -B MonographV2/Chapter03/replay.py
python -B MonographV2/Chapter03/test_replay.py
python -B MonographV2/Chapter03/replay.py --build
```

The optional clean rebuild uses Lean 4.37.1 and [the locked dependency checkouts](../../StructureCompetition/Lean/lake-manifest.json). Add `--packages PATH` for packages stored elsewhere. It checks all modules in the import closure with one Lean process at a time, trust level zero, warnings as errors and both implicit-variable options disabled. It repeats all axiom inspections and runs `leanchecker -v` on the rebuilt project modules. Generated objects stay in a temporary directory.
