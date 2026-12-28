# Physical transition proofs in the first kernel replay

The eight parts cover 1,303 modules in 64 disjoint batches. They account for 113,969 declarations, including 110,108 theorem declarations. The additional named checks inspect the axioms of 75 selected results. The counts include generated declarations.

The [scope](../PhysicalKernel/Scope.json) fixes this part of the calculation and its dependency hashes. The [index](Index.json) records the source revision, run and artifact digests for every part. Each folder has the original proof receipt, kernel logs and a summary. The reader derives the exact expected kernel invocations and inspections, compares their results and checks agreement on every product. Later stages must match these products before using the calculation.

[Eight original jobs](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52215093781) used the [stock checker](../PhysicalKernel/physical.py). Use `python -B replay.py` for the stored evidence and `python -B test_replay.py` for the rejection tests. A new kernel calculation requires the compiled Lean modules as in the [workflow](../../.github/workflows/physical-kernel.yml).
