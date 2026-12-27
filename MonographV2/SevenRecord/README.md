# Chapter 7 · Intrinsic strategies

This is an offline check of the earlier Windows audit of the [geometry and presentation theorems](../../StructureCompetition/Lean/Audit/CHAPTER7_BLIND.zh.md). It is separate from the 147-module Linux replay of the [first-edition additions](../EditionReplayReceipts/README.md). Some sources occur in both checks.

The [record](Record.b64) preserves the original raw log, recursive source digests, named axiom results, environment counts, probe programs and four external statement checks. Decode the base64 payload, decompress with zlib, then base64-decode the individual entries of the JSON object. The project sources are in [StructureCompetition/Lean](../../StructureCompetition/Lean). The four statement checks are [also published here](../../StructureCompetition/Lean/Audit/CHAPTER7_BLIND_CHECKS.zh.md).

The reader checks the 283 file hashes and both published corpus digests. It recomputes each historical build key from the original bytes followed by the string representation of the ordered list of parent keys. These keys identify recursive source inputs. They do not certify the bytes of compiled objects. The log has 285 successful module compilations, including two repeated entries, and 30 successful import-based kernel batches covering all 283 modules after their last compilations. Two earlier attempts at the external checks failed. Their successful replacements are required, and the failed attempts are excluded from the totals.

The last complete environment report covers 2,549 declarations, including 1,829 theorems. All 1,162 named axiom queries and the module reports are checked against the standard set of axioms. The archived Windows report describes the compiler and flags. These scripts run no Lean build.

From the repository root, use Python 3.11 or later.

~~~sh
python3 -B MonographV2/SevenRecord/replay.py --repo .
python3 -B MonographV2/SevenRecord/test_replay.py --repo .
~~~
