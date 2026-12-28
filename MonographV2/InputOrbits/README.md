# Two examples with full affine input orbits

These sources treat the three register spaces in Section 10.5.2. The [explicit products](Lean/OrbitPrograms.lean) generate the indicated spaces. An [invertible affine substitution](Lean/OrbitBridge.lean) transports the entire program, including each of its intermediate spaces.

The [zero-product tests](Lean/OrbitZeroTable.lean) work with all ordinary coefficients, including the leading coefficient. The [rescaling argument](Lean/OrbitScaling.lean) turns local coverage at a pure power into attainment at every real target of the same exact degree. The middle charts concern degrees [20](Lean/OrbitMiddleFinal20.lean) and [32](Lean/OrbitMiddleFinal32.lean). For two further products the [upper bounds](Lean/OrbitUpper.lean) apply to arbitrary continuations. The two explicit charts target nonempty interior at [34](Lean/OrbitOpenFinal34.lean) and [56](Lean/OrbitOpenFinal56.lean).

Run `python -B charts.py` to check [source hashes and imports](Plan.json). The [build](../../.github/workflows/input-orbits.yml) uses strict Lean 4.37.1. These are statements about the given families of prefixes. The unrestricted density maxima for six, seven and eight products remain open.

The [joint theorem](Lean/OrbitTable.lean) combines the four charts and the exclusions. The [integer determinants](Lean/OrbitHistoryFinal.lean) and the [specific point at unit scale](Lean/PrefixWitness.lean) are separate roots. The open-image maxima in the two examples are $(6,20,34)$ and $(8,32,56)$. The corresponding first two density maxima are $(4,20)$ and $(7,32)$. The last density maxima need only upper bounds for the strict inequalities.
