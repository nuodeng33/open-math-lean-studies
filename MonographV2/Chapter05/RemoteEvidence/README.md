# Chapter 5 · Returned Lean records

The [index](Index.json) identifies each build and its precise theorem statements by name. The packets contain the strict and kernel transcripts, probe hashes and object hashes. All earlier object references are checked against the published source records. Shared modules occur in more than one closure.

| Run | Total modules | New audit scope | Declarations | Theorems | Endpoints |
| --- | ---: | ---: | ---: | ---: | ---: |
| [wiring](Receipts/wiring.b64) | 226 | 124 | 4001 | 2978 | 4 |
| [limits](Receipts/limits.b64) | 756 | 126 | 4008 | 2984 | 9 |
| [table](Receipts/table.b64) | 302 | 198 | 3716 | 2580 | 12 |

Run from the repository root. The extraction command writes the original Lean probes, logs and digests to a new directory.

~~~sh
python3 -B MonographV2/Chapter05/RemoteEvidence/replay.py
python3 -B MonographV2/Chapter05/RemoteEvidence/replay.py --extract "$DEST"
~~~

See [the template construction](../Transfer/README.md) and [the printed eight-row table](../PrintedTable/README.md) for the exact sources and clean build instructions.
