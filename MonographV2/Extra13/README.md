# ReviewB · thirteen systems from the original sources

[SourceMap.json](SourceMap.json) indexes 176 modules from the pinned [archive](../ExtraIndex/History.zip) and its three [support files](../Finite/Lean/BReflection). The original claim numbers are 109, 155, 157–162, 178, 180, 182, 186 and 188. Cases 158 and 162 each retain their individual and family proofs. This gives 15 named terminal proofs for 13 systems. Eleven systems have unit ideals. For 178 and 186 the five targets are the separate coordinates a, f, s, n and m over the field with 10,007 elements.

The [existing driver](../ExtraIndex/build.py) first reconstructs the historical equations, checks the exact sources and compares the original variable orders against [ReviewB](../../Monograph/ABC/ReviewB/bases.json.xz). The wrapper selects the dependencies of the 15 terminals in the original topological order. A source check alone gives no new kernel evidence.

Run the following from the repository root with Python 3.11. The build requires absolute Linux paths to the Lean 4.37.1 binaries, the nine pinned package checkouts with Mathlib caches and a fresh output directory.

~~~sh
D=MonographV2/Extra13
python3 -B "$D/run13.py"
python3 -B "$D/test_run13.py"
python3 -B -u "$D/run13.py" --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
python3 -B "$D/run13.py" --verify "$OUT/Receipt.b64" --sha "$SHA256"
python3 -B "$D/test_run13.py" --verify "$OUT/Receipt.b64" --sha "$SHA256"
~~~

The [workflow](../../.github/workflows/extra-13.yml) runs 176 strict builds, eight declaration audits and 15 batches of verbose Lean kernel replay. A successful build writes `Report.json` and `Receipt.b64`. Verify the latter against the digest from the run. The input map, historical logs and diagnostic output from an incomplete run have no standing as a completed receipt.
