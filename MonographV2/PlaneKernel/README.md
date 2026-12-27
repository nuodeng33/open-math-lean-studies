# Independent replay for the actual plane argument

The [strict build](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52143862281)
connects the 1,222 modules used by the [conditional application](../PlaneChecks/Lean/OrderedPlaneSection.lean).
The checker recomputes its recursive digest from each original source, import,
compiler setting and product. A changed input or companion file invalidates the
digest before any module is used. It audits the three final declarations, then
runs the stock Lean 4.37.1 checker across the entire project closure in 44
batches. Since a target name also selects its submodules, the batches keep
each such family together. Every module must occur exactly once.

Run `python3 -B MonographV2/PlaneKernel/plane_replay.py` for the source graph.
The [workflow](../../.github/workflows/plane-kernel.yml) runs the checker and
validates the resulting record. The parity premise belongs to the ordered
degree calculation in Chapter 3.
