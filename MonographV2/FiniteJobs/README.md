# Chapter 3 finite-field jobs

These are **candidate certificates**. The input inventory alone proves none of the five unit-ideal statements. System 019 does not occur in this batch.

Each job reconstructs an original ReviewB system in characteristic 31. It uses the packed terms, shifts and bounded coefficient operations already checked in [Finite](../Finite). Its end theorem asserts membership of 1 in the ideal spanned by the original rows. No inference about the parity of the total ordered degree follows from an individual system.

| System | ReviewB case | New files | Total project modules | Final theorem module |
|---|---|---:|---:|---|
| 236 | te0300b_t | 27 | 34 | CF236.Final |
| 234 | te0300b_c | 43 | 50 | CF234.Final |
| 249 | te0400b | 56 | 63 | CF249.Final |
| 275 | te1000w_r | 35 | 42 | CF275.Final |
| 002 | au00g | 42 | 49 | CF002.Final |

[Plan.json](Plan.json) pins the module order, exact imports, source hashes, original polynomial hashes, theorem names and toolchain. Shared inputs use seven files in [Finite/Lean/BReflection](../Finite/Lean/BReflection). The [original equations](../../Monograph/ABC/ReviewB/bases.json.xz) and [package lock](../../StructureCompetition/Lean/lake-manifest.json) come from this repository.

## Rebuild

From the repository root, check the sources of all five jobs with Python 3.

~~~sh
J=MonographV2/FiniteJobs/jobs.py
python3 -B "$J"
python3 -B MonographV2/FiniteJobs/test_jobs.py
~~~

Run one job with the absolute paths of the Lean 4.37.1 bin directory, the checked-out Lake package directory, and a new output directory. The example uses shell variables containing these paths. Each job requires its own new directory. Use Linux for this verification driver.

~~~sh
python3 -B "$J" --case 236 --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
~~~

The runner checks package commits and tracked files, reconstructs the 64-bit coefficient words against the original equations, and validates the exact endpoint statement. It builds with trust zero, warnings as errors, and both implicit-variable options disabled. It compares the sources and compiled objects before and after inspection and replay. The stock leanchecker executable runs with the verbose flag over exactly the job namespace and its seven dependencies.

The generated Inspect.lean imports every module with private data. It runs collectAxioms on every declaration and rejects local axioms or any dependence beyond propext, Classical.choice and Quot.sound. Each AUDIT line gives the module, total declaration count, theorem count and a character for each declaration in module order. Subtract 65 from its character code. Bits 0 through 2 denote the three allowed axioms in the order above. Bit 3 marks a theorem. The final theorem also has a separate axiom printout, checked against the strict build.

## Return and check the evidence

The runner saves the full JSON record and the compressed transfer file in the output directory. The record includes each strict transcript, Inspect.log, Kernel.log, source and object hashes before and after verification, the declaration summary, the exact endpoint, dependency hashes and the exit status of each check. Its transfer representation is UTF-8 JSON compressed with zlib and encoded with base64.

Get the number of pieces and SHA256 of the concatenated base64 characters. Request pieces individually, starting at 1. All but the last contain exactly 12,000 characters. Each command prints just one requested piece.

~~~sh
python3 -B "$J" --read "$OUT" --part 0
python3 -B "$J" --read "$OUT" --part 1
~~~

Concatenate the pieces in numerical order and verify at the receiving repository with the SHA256 from part 0. Whitespace between pieces is ignored.

~~~sh
python3 -B "$J" --case 236 --verify "$JOINED" --sha "$SHA256"
~~~

A valid record is evidence for the exact stated job. Repeating the build in another new directory independently checks all its proof terms.
