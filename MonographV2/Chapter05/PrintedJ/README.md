# Independent checks of two printed Jacobians

These are input files for Chapter 5 §5.11. Row numbers start at zero. Row 1 has dimension 1,072 and printed residue 659 modulo 1,009. Row 6 has dimension 1,123 and residue 390. Each job proves the original seed-1234 Jacobian determinant from the actual gate and readout coefficients. The Lean endpoint is `MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedDense.Ri.printed_det`, with i replaced by its decimal index. A source packet alone is no evidence of a successful run.

Use Python 3.10 or later. Each job needs only `jobs.py`, `plan.json`, `common.json.xz` and the corresponding `Ri.json.xz`. The compressed JSON objects map module names directly to UTF-8 source text. The shared payload contains 95 exact sources in the released PrintedShort closure and 13 determinant verification modules. Each row adds eleven modules and one inspection script. The plan pins all text with original line endings, including inputs with CRLF. Keep `jobs.py` and `plan.json` in their original LF form. The scripts require no NumPy or project checkout.

## Preview inputs

```sh
python3 -B jobs.py --case 1
python3 -B jobs.py --case 1 --extract /new/location/sources
python3 -B jobs.py --mathlib
```

The last command prints all 31 direct Mathlib module names. The same inventory is in `mathlib.txt`.

## Compile and inspect

Supply Linux x64 Lean 4.37.1 with the official checker, plus the nine pinned Git checkouts and dependency caches in a Lake packages directory. Use a new output path for each case. Add `--resume` only to resume a job in its existing directory. The driver checks source and object identities against the completed steps.

```sh
python3 -B jobs.py --case 1 --bin /lean/bin --packages /project/.lake/packages --output /new/out1
python3 -B jobs.py --case 6 --bin /lean/bin --packages /project/.lake/packages --output /new/out6
```

The 74 original MatrixCertificates dependencies use their released `-j1 --trust=0` flags. Every other module, including all 24 PrintedDense modules, also uses `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. Diagnostics and nonzero exits fail the job. Independent checks use `leanchecker -v` on each PrintedDense module. The audit contains both Lean’s `collectAxioms` and `#print axioms` for each declaration plus an explicit endpoint check. Only subsets of the three standard axioms are accepted.

## Retrieve the evidence

The final summary reports the SHA-256 of `verified.json`, the SHA-256 of the ASCII packet `receipt.b64` and the number of fragments. Each fragment contains at most 11,200 base64 characters. Read the fragments in ascending order, starting with zero and ending one before the count. A complete packet contains the receipt and all 144 original UTF-8 logs, compressed with zlib. It omits the binary Lean objects. Keep these files together with the exact four input files for each case.

```sh
python3 -B jobs.py --output /new/out1 --chunk 0
python3 -B jobs.py --case 1 --verify receipt.b64 --save /new/checked1
```

A receiving host can concatenate the fragments with or without newlines. Compare the two hashes in the verifier output to the independently returned summary. This check verifies the recorded identities and every log, including the whole declaration table. The driver records each main object digest plus the digest of the mapping from all artifact names to their digests. An independent rebuild on another host can compare its own object hashes to those in the receipt before using them for downstream linkage.

## Recorded runs

The two rows passed in independent Linux builds. Modulo 1,009, the determinant is 659 at dimension 1,072 in row 1 and 390 at dimension 1,123 in row 6. The [receipt index](Receipts/index.json) identifies both the canonical record and the compressed archive. Run these checks from this directory to verify the 119 compiled modules, 24 dedicated kernel replays for each row and their declaration audits. Row 1 covers 891 declarations including 633 theorems. Row 6 covers 900 declarations including 641 theorems. The two builds agree on every shared artifact digest.

```sh
python3 -B verify_closure.py
python3 -B test_baseline.py
```

All 95 common sources match [PrintedShort](../PrintedShort). The 74 MatrixCertificates objects differ from the earlier compilation. The [separate replay](Receipts/base1.json) checks the complete set of 95 Linux dependencies with the official checker. The two determinant builds agree on all 108 overlapping modules, including every object and its dependency list. Each row has kernel coverage for all 119 modules. The union has 130 distinct modules.

To repeat the additional check against an existing build, preserve the result in a separate file.

```sh
python3 -B baseline.py --case 1 --bin /lean/bin --packages /project/.lake/packages --output /new/out1 --result /new/base1.json
```
