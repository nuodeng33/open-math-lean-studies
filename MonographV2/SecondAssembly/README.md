# Even mass on the second pencil

The [second mass theorem](Lean/SecondActualEven.lean) substitutes the 29 boundary tests and the four axis memberships into the second-pole calculation. It also gives the evenness of the intermediate degree of the first specialization. The theorem quantifies over every enumeration of the primes of the second integral closure.

The [two point exclusions](Lean/BothPointsExcluded.lean) retain the exact targets at 31. The [geometric consequence](Lean/FillingForcesFirst.lean) uses the original [mass obstruction](Lean/OrderedFillingMass.lean). If either filling existed, an odd mass would have to occur on the first pencil. This step leaves the first mass to be decided.

The [joint verifier](assemble.py) matches 4,988 source hashes, checks recursively pinned products and rebuilds every consumer whose direct inputs have changed. Each declaration in the specified endpoint modules is checked for new or unsupported axioms. The stock kernel checker replays the new objects against the common set of imports. The two earlier components retain their [tied-point replay](../TiedConclusionReceipts/README.md) and [actual-plane replay](../PlaneKernel/README.md).

Run `python3 -B MonographV2/SecondAssembly/assemble.py` for a source check and add `--verify FILE --sha SHA256` for saved evidence. The [workflow](../../.github/workflows/second-assembly.yml) names the exact Linux inputs.
