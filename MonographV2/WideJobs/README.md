# Chapter 3 finite-field candidates

These are candidate certificates. No case is counted from this directory alone. They are independent of the partial reduction of system 019.

| Job | Chart | New modules | Full dependency closure | Targets | Download list |
|---|---|---:|---:|---|---|
| 041 | pdb00 | 25 | 36 | unit ideal | [paths](Paths/041.txt) |
| 226 | te0100w | 19 | 30 | unit ideal | [paths](Paths/226.txt) |
| 020 | mb00 | 20 | 31 | unit ideal | [paths](Paths/020.txt) |
| 238 | te0300w | 26 | 37 | unit ideal | [paths](Paths/238.txt) |
| 177 | psq0 | 28 | 39 | a, f, s, n, m in the ideal | [paths](Paths/177.txt) |
| 028 | nab00 | 47 | 58 | unit ideal | [paths](Paths/028.txt) |

Each path list contains every required file at its repository-relative path. [Plan.json](Plan.json) fixes the exact import order, Lean and Mathlib versions, source hashes, variable order and original ReviewB equations. The public dependencies in [Chapter03](../Chapter03/Lean/BReflection) implement wide arithmetic. System 003, in the larger batch, uses [Finite](../Finite/Lean/BReflection) instead.

The input and endpoint modules are plain Lean sources in [Lean](Lean). [Proofs](Proofs) stores the interior source files separately as base64 text of zlib-compressed UTF-8. The driver checks the compressed file hash, exact decoded size, normalized hash, and the hash after restoring the original line endings. Each row is decoded and compared term by term with the pinned ReviewB archive. Both candidate formats use five bits per exponent and fourteen bits per scalar.

## Commands

From the repository root, check a job without running Lean. To inspect the uncompressed sources, use a new directory for the optional materialization step.

~~~sh
J=MonographV2/WideJobs/jobs.py
T=041
python3 -B "$J" --case "$T"
python3 -B "$J" --case "$T" --materialize "$SOURCES"
~~~

For a clean Linux build, supply absolute paths for the Lean 4.37.1 bin directory, checked-out Lake packages and a fresh output directory. Each job has its own output.

~~~sh
python3 -B "$J" --case "$T" --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
~~~

The build requires trust zero, warnings as errors and both implicit-variable options disabled. The runner verifies clean dependency revisions, compiles modules in topological order, audits every declaration including private ones, and runs the stock leanchecker with its verbose flag. The ordered source inventory and pre/post hashes of each source and object are recorded with the original logs. Each positional audit code is the character with ordinal 65 plus the three axiom bits for propext, Classical.choice and Quot.sound, followed by the theorem bit. The inspector rejects new axioms, checks every dependency, and prints the axiom set for each designated theorem. All direction targets must pass for a direction case.

## Return and validate the record

The report includes the unabridged strict, inspection and kernel outputs. The transfer file contains JSON compressed with zlib and encoded as base64. Part zero prints the piece count and SHA256 of the concatenated characters. Request parts starting at 1. Each part except the last has exactly 12,000 characters. Verify their ordered concatenation with the returned digest.

~~~sh
python3 -B "$J" --read "$OUT" --part 0
python3 -B "$J" --read "$OUT" --part 1
python3 -B "$J" --case "$T" --verify "$JOINED" --sha "$SHA256"
~~~

The optional input tests exercise failure handling and multi-piece transfer.

~~~sh
python3 -B MonographV2/WideJobs/test_jobs.py
~~~
