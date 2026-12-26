# Chapter 3 · Further original residue equations

The [index](Index.json) connects 36 systems outside the [265-system baseline](../TransferIndex/README.md) to the original [ReviewB equations](../../Monograph/ABC/ReviewB/bases.json.xz). It records **34 unit ideals** and **two direction ideals**. Both direction lists are ordered as $a,f,s,n,m$ and use characteristic 10007. Among the unit cases, 31 use characteristic 31 and three use characteristic 10007.

| Source | Scope |
| --- | --- |
| Individual modules | 001, 029, 031, 033, 035, 042, 053, 057, 060, 085, 109, 155, 158, 162, 178, 180, 182, 186, 188, 194, 211, 213, 215, 218, 223, 231, 247, 260, 262, 270, 295 and 300 |
| Shared family | 157 through 162. Each system appends its own inverse constraint to a common list of polynomials. |
| Overlap | 158 and 162 each have an individual proof and a family proof. Each contributes one system to the total. |

The comparison decodes the Lean integers and tests the ordered coefficients and exponent vectors of 544 rows with 29,566 nonzero terms. It also checks the variable order, field, fuel bound, ideal in each theorem and all ten directional targets.

## Historical evidence

[History.zip](History.zip) preserves the original 393 case modules and one family helper with the recorded logs and digests. Three common support files come from the [finite certificates](../Finite/Lean/BReflection). All 397 sources are needed to reproduce the entire collection.

The 33 terminal receipts identify the source, compiled object, compiler log and a zero-byte checker log. The 38 printed statements use only the standard three axioms. There are object digests for 372 case modules, including the 33 terminals. The other 21 intermediate modules have a source and a compiler log. This archive contains no compiled objects. The silent checker logs cannot show which declarations were replayed. The historical comparison adds no new independent kernel runs to the tally.

## Verification

From the book repository root, use Python 3.11 or later. The optional extraction writes the original sources, old logs and a topological module order to a new directory.

~~~sh
python3 -B MonographV2/ExtraIndex/replay.py
python3 -B MonographV2/ExtraIndex/test_replay.py
python3 -B MonographV2/ExtraIndex/replay.py --extract "$FRESH"
~~~

For a fresh build, use the Linux Lean 4.37.1 binaries and the nine packages from the [Lake manifest](../../StructureCompetition/Lean/lake-manifest.json). Supply absolute paths and an unused output directory with ample space. Without the output argument the driver checks its plan only.

~~~sh
J=MonographV2/ExtraIndex/build.py
python3 -B "$J"
python3 -B -u "$J" --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
python3 -B "$J" --verify "$OUT/Receipt.b64" --sha "$SHA256"
~~~

The build requires trust zero, 17 groups of declaration inspections and 34 batches of verbose kernel checks. It rechecks the source and object digests before writing a receipt. Neither the source comparison nor the finite-field conclusions determine the characteristic-zero degree of the pencil.
