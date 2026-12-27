# Fresh kernel evidence for five chapters

[All five jobs](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52155761597) ran from empty project build directories on Linux with Lean 4.37.1. Each job recovered the [original graph](../EditionOne/README.md), compiled the sources, checked the declarations and replayed every module in the stock kernel. These figures describe the original source graphs. Later extensions have their own records.

| Chapter | Modules | Declarations | Theorems | Kernel batches |
| --- | ---: | ---: | ---: | ---: |
| [1](Chapter01/Accepted.json) | 13 | 309 | 195 | 1 |
| [2](Chapter02/Accepted.json) | 230 | 6,912 | 5,993 | 9 |
| [7](Chapter07/Accepted.json) | 147 | 2,776 | 2,196 | 6 |
| [8](Chapter08/Accepted.json) | 293 | 5,642 | 4,596 | 9 |
| [9](Chapter09/Accepted.json) | 566 | 5,622 | 4,713 | 10 |

The 1,249 compilation records cover **1,112 distinct modules**. All occurrences of each shared module agree in source and compiled products. Counts of declarations and theorems in different rows can overlap.

The [index](Index.json) gives the run, revision and SHA-256 digests. Each subdirectory contains the original strict summary, the complete compressed record and a short acceptance report. Verify the evidence with Python 3.11 or later from the repository root.

~~~sh
python3 -B MonographV2/EditionReplayReceipts/replay.py
python3 -B MonographV2/EditionReplayReceipts/test_replay.py
~~~

The [rebuild driver](../EditionReplay/README.md) also supports a new run from the source graph for each chapter.
