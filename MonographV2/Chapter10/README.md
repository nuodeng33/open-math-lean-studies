# Chapter 10 · Sign approximation on components

The two independent proof trees below supply the component theorems used in §10.2. The [presentation examples](../../Monograph/Audit/MF01/README.zh.md) also explain the distinction between raw weights and a connected-fiber change of presentation in Chapters 7 and 10. Other results in Chapter 10 have separate dependencies.

| Result | Where to start |
| --- | --- |
| The four-product raw coefficient map has 1,024 connected components on each of the three coincident opening loci. Their outputs have two distinct closures. A single weight in each component approximates an entire error profile uniformly. | [FOUR theorem](FOUR/src/FourFinal.lean) and [norm distances](FOUR/src/FourNormDistance.lean) |
| At arbitrary budget, each admissible component has the full pointwise infimum, with one weight for the uniform profile assertion. The robust, maximal and locally open loci refer to the original raw map. | [GENERAL theorem](GENERAL/GeneralRawFinal.lean), [robust subset](GENERAL/GeneralRawRobustFinal.lean) and [certificates](GENERAL/GeneralSectionEight.lean) |

The input statements are [FOUR](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/FOUR.md) and [GENERAL](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/GENERAL.md). Both archived copies include one additional terminal newline, which the verifier accounts for when matching the Git blobs. The original manifests cover their complete archived bytes.

## How to check the evidence

Run `python -B replay.py` and `python -B test_replay.py` in this directory. These commands read the 524 archived files, check both pinned manifests, compare module orders and source hashes, and inspect the independent object receipts and axiom reports. They run offline. The 59-module FOUR record distinguishes 45 independent module checks from 14 matches to previous source and object hashes. GENERAL records 147 independent compilations and a final audit with nine named declarations. Its [verification note](GENERAL/INDEPENDENT-VERIFY.md) explains the missing dependency in the first attempt and the successful continuation.

For a fresh Lean 4.37.1 replay, prepare Mathlib at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its pinned dependencies. Follow the commands in [FOUR](FOUR/README.md) and [GENERAL](GENERAL/README.md) separately. Never put both trees on a shared Lean search path. Of 19 overlapping module names, `Additional` and `ErrorConsumer` have distinct sources. The two archived `RawCompiler` object hashes also differ despite identical source bytes. Each tree is checked against its own manifest.
