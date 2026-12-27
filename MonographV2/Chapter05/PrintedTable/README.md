# Chapter 5 · The eight finite maps

The source inventory has 302 Lean modules. The proof target is [the original seed-1234 construction](../PrintedShort/original-determinants/replay.json). Row numbering starts at zero. All displayed residues use modulus 1009. Each row has its own archive. The last two columns are the two modular determinant claims.

| Row | Length | First determinant | Jacobian |
| ---: | ---: | ---: | ---: |
| 0 | 1220 | 455 | 560 |
| 1 | 1072 | 118 | 659 |
| 2 | 932 | 813 | 522 |
| 3 | 1334 | 735 | 576 |
| 4 | 1342 | 609 | 884 |
| 5 | 547 | 892 | 888 |
| 6 | 1123 | 552 | 390 |
| 7 | 1905 | 569 | 366 |

The inspection covers 198 modules in `PrintedDense`. It requires the eight individual Jacobian equalities and four statements in `PrintedDense.Table`. The latter combine the residues, nonvanishing over the reals, the layouts and simultaneous realization of all requested blocks by the original variations. The [complete record](../RemoteEvidence/Index.json) verifies all twelve claims. The [first determinant proof](src/SegmentTransfer/PrintedTable.lean) and [Jacobian and surjectivity proofs](src/PrintedDense/Table.lean) are byte-for-byte copies from the checked support archive. The repository check compares both files with the archive and the recorded source digests.

For rows 0, 3, 4, 5 and 7 the last block ends exactly at the matrix length. At that endpoint the rewrite with `entries_len` closes the bound by reflexivity. The source reader removes the subsequent redundant `decide` from that block only. It checks both the original and compiled SHA-256 digests against the plan. All nine ZIP files, including all integers, block boundaries and theorem statements, remain unchanged.

## Check the sources

Use Python 3.10 or later. Download the files with their original bytes, including the nine ZIP archives. The plan fixes the full import graph, every source byte, the inspection code and the SHA256 of each archive. The optional comparison against the other two packets needs a full checkout.

~~~sh
cd MonographV2/Chapter05/PrintedTable
sha256sum -c SHA256SUMS
python3 -B jobs.py --case table --archives ..
python3 -B test_inputs.py
python3 -B jobs.py --case table --mathlib
~~~

## Build and replay

Supply the absolute bin directory of Linux Lean 4.37.1, a Lake packages directory with the nine pinned dependencies and a new absolute output directory.

~~~sh
python3 -B -u jobs.py --case table --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
~~~

The driver checks compiled artifacts, all direct imports, exit codes and complete logs at each restart. Use `--resume` to continue an interrupted run. To reuse a successful local [PrintedJ](../PrintedJ/README.md) build, supply `--reuse` with the original build directory and `--pin` with the SHA256 of its verified.json. An intact object directory, sources and strict logs are required.

The two PrintedJ jobs share 108 modules. Their 130 distinct modules and nine more dependencies from [PrintedShort](../PrintedShort/README.md) are eligible for replay reuse only if the source, object and direct imported object hashes agree. PrintedJ also requires matching companion artifacts. The archive check runs the earlier closure verifier. All other modules require new independent kernel replays. Use `--full` to replay the entire closure again.

## Check returned evidence

The verifier reconstructs the source closure, checks every log and compares `collectAxioms` with individual `#print axioms` outputs. It checks the twelve required theorem names separately. Read chunks of at most 11,200 base64 characters, starting at zero. The final build line gives the receipt hash, packet hash and chunk count.

~~~sh
python3 -B jobs.py --case table --output "$OUT" --chunk 0
python3 -B jobs.py --case table --verify "$OUT/table.b64" --packet "$PACKET" --receipt "$RECEIPT" --archives ..
~~~
