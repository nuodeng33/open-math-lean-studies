# Splitting large Chapter 3 certificates

[System 193](../LargeJobs/Paths/193.txt) has four ideal membership goals. Compiling its original block 8 exceeded the available memory on a 16 GiB worker. This directory supplies a method and input tests. Partitions and checkpoints confer no proof credit.

The original runner and plan in [LargeJobs](../LargeJobs/) or [WideJobs](../WideJobs/) are identified by their hashes. Their verifier compares the generators term by term with the ReviewB input. The new driver splits interior blocks between pairs of definitions and lemmas. Each piece repeats the namespace and options and imports the preceding piece. The last takes the original module name. Concatenation of the bodies with the original header and footer must recover the whole source byte for byte. The original inputs, route lemmas and endpoints stay intact.

With the required files in their repository paths, run from the repository root.

~~~sh
J=MonographV2/SplitJobs/replay.py
python3 -B "$J" --case 193
python3 -B MonographV2/SplitJobs/test_replay.py
python3 -B -u "$J" --case 193 --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
~~~

The first command checks source reconstruction. The second runs rejection tests. The third is a clean Linux build with absolute paths to Lean 4.37.1 and the pinned packages. Use a fresh output directory. For an interrupted run, repeat the third command with `--resume` and the original directory. Each retained step checks the run identity, its inputs, the log and any Lean output files before reuse. Only successful steps are recorded. If a strict process for a multi-pair piece runs short of memory, the driver subdivides it further.

All steps keep trust at zero, reject warnings, disable automatic implicit variables and use synchronous elaboration. The driver checks every declaration including private declarations and prints the axiom dependencies of every endpoint. It runs the stock `leanchecker -v` on batches of exact module names. Every module must occur exactly once in the declaration and replay records. The receipt records partitions, source and object checksums, direct imports, logs, timings and exit codes.

~~~sh
python3 -B "$J" --read "$OUT" --part 0
python3 -B "$J" --read "$OUT" --part 1
python3 -B "$J" --case 193 --verify "$OUT/Receipt.b64" --sha "$SHA256"
~~~

Part zero gives the SHA256 of the transfer text and the number of 12,000-character parts. Read the pieces starting at 1. The verifier reconstructs every module again from the original sources and recorded boundaries before checking the receipt.
