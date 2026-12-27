# From a filling to an odd pole mass

The [new theorem](../OrderedAssembly/Lean/OrderedFillingMass.lean) applies to the framed and the unframed boundary conditions on the actual union. Either filling would force an odd mass on at least one of the two original pencils.

The [joint run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52155573830) restored the [tied point proof](../TiedConclusionReceipts/README.md) and the [actual planes](../PlaneKernelReceipts/README.md). Their 96 shared modules agreed in source and compiled products. This accounts for 2,295 + 1,222 − 96 = 3,421 imported modules. The remaining module is the new endpoint. Its strict compilation, declaration audit and kernel replay all used the same import directory.

The [index](Index.json) records the source revision, parent hashes and the digest of the joint proof. Run these checks with Python 3.11 or later from the repository root.

~~~sh
python3 -B MonographV2/OrderedAssemblyReceipts/replay.py
python3 -B MonographV2/OrderedAssemblyReceipts/test_replay.py
~~~

See [the assembly instructions](../OrderedAssembly/README.md) for the full build. This implication alone does not determine either mass.
