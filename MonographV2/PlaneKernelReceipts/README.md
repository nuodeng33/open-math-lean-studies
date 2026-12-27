# The actual planes of the three histories

The [strict compilation](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52143862281) and [stock kernel replay](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52149969895) use the same recursive digest for all 1,222 modules under the actual-plane argument. The replay checked those modules in 44 batches. It also audited every declaration of [the section module](../PlaneChecks/Lean/OrderedPlaneSection.lean) and recorded the standard axioms for its three theorems.

All three theorems have the explicit hypothesis that the ordered degree is even. They yield even generic counts of the B planes, empty prescribed zeros for a relative section and an everywhere nonvanishing choice of perpendicular vector. A vector chosen continuously for each plane need not be independent of the plane.

The [index](Index.json) identifies the compiled graph, replay run, revision and hashes. The [summary](Accepted.json) lists the three conclusions. The compressed [record](Receipt.b64) contains all batch transcripts, object hashes and the declaration inspection.

~~~sh
python3 -B MonographV2/PlaneKernelReceipts/replay.py
python3 -B MonographV2/PlaneKernelReceipts/test_replay.py
~~~

See the [replay instructions](../PlaneKernel/README.md) for an independent Lean run.
