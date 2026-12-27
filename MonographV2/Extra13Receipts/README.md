# Thirteen ReviewB systems rebuilt in Lean 4.37.1

The [source build](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52146066606/job/161245868857) checked the original generators, compiled 176 modules under strict settings and replayed all of them with the stock kernel checker. Eight declaration audits covered 1,197 declarations, including 710 theorems. Every one of the 199 separate transcripts matched the corresponding entry in the [saved receipt](Receipt.b64).

The [report](Report.json) lists 15 named proofs. The individual and family proofs of systems 158 and 162 are both retained. Eleven systems give the unit ideal. Systems 178 and 186 give the five coordinate conclusions over the field of 10,007 elements. The [source map](../Extra13/SourceMap.json) specifies the exact generator order and targets.

From the repository root, run these commands with Python 3.11 or later.

~~~sh
python -B MonographV2/Extra13Receipts/replay.py
python -B MonographV2/Extra13Receipts/test_replay.py
~~~

The first command recovers the historical sources and checks the saved evidence. The second tests modified files, altered input maps and corrupted verification transcripts. See the [build instructions](../Extra13/README.md) for a new Lean run. The [index](Index.json) records the original revision, job and digests.
