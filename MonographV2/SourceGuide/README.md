# Matching chapters to Lean statements

[Claims.tsv](Claims.tsv) connects Chapters 1, 2, 7, 8 and 9 to 222 declaration sites in 144 source files. A statement can have several proofs or auxiliary lemmas. A proof can occur in more than one section. Rows marked **Section index** retain references from the earlier index alongside the individual results. The table contains 280 links. Its last column uses SHA-256 with LF line endings.

The [reader](replay.py) checks the source hashes, declaration names, line numbers and the presence of the sources in the indicated proof inventories. It also checks the six earlier records for the core calculations of Chapter 1. These describe 190 module replays and 1,502 named proofs, with 207 distinct files after upstream dependencies are included. The reader validates the original records, including the build files, compiler and Mathlib commits, import inventories and axiom lists. A source reference alone cannot establish the mathematical scope of a theorem.

| Evidence label | What to read |
| --- | --- |
| EditionReplay and chapter number | [Five independent Linux builds](../EditionReplayReceipts/README.md) |
| FirstChapter, FixedAReceipts, PairNorms | [Secants](../FirstChapter/README.md), [fixed triple](../FixedAReceipts/README.md) and [norm comparison](../PairNorms/README.md) |
| SevenRecord | [Historical independent checks](../SevenRecord/README.md) |
| Chapter04, Upper | [Joint closures](../Chapter04/README.md) and [monic coefficient neighborhoods](../Lean/Ch6Upper/MonicNeighborhood.lean) |
| Monograph package | [Earlier Lean sources](../../Monograph) under the indicated package, with its AUDIT.json and declaration table |

Use `python -B replay.py` and `python -B test_replay.py` to check the records and rejection cases. The [repository check](../check_all.py) also runs the individual readers.
