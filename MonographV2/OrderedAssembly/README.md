# Ordered mass and the two filling problems

The [mass obstruction](Lean/OrderedFillingMass.lean) shows that a filling of either kind would require an odd pole mass on at least one of the two original pencils. The argument uses the ordered degree formula and the topological obstruction for the actual union of planes.

The [assembly](assemble.py) combines the previously checked [tied point calculation](../TiedConclusionReceipts/README.md) with the [actual planes](../PlaneChecks/README.md) in one Lean import environment. The two parent graphs share 96 modules. Each shared module must have identical source bytes and identical compiled products. The probe reads the tied point exclusion, the three plane implications and the new obstruction together. The joint build has 3,422 modules. Its additional independent kernel replay covers the new endpoint. The [separate plane replay](../PlaneKernel/README.md) checks the entire plane side.

Use `python3 -B MonographV2/OrderedAssembly/assemble.py` for the input check. A new build requires the exact Linux products and versions listed in the [workflow](../../.github/workflows/ordered-assembly.yml). A saved receipt can be checked offline with `--verify FILE --sha SHA256`. This stage does not decide the parity of either mass.
