# Chapter 6 · Real open images at degree 56

For every one of the 21 horizontal and 11 tilted labels, there is a nonempty ordinary open set in the space of 57 real coefficients. Every point of that set is produced by an eight-product program with the prescribed degrees. The two quantified results are [`horizontal_exact_history_open` and `tilted_exact_history_open`](Open32/src/Sec5All32.lean).

Each label has its own open set. This result does not decide whether the union is dense, or whether the maximum degree for density with eight products is 56. The list of all possible histories requires a separate sieve.

## Reading the proof

The [aggregate](Open32/src/Sec5All32.lean) retains the original eight pivot degrees and the output degree for each program. For example, [Path 23](Open32/src/EndPath23.lean) combines a [parameterized circuit](Open32/src/RankPath23.lean), [nine local degree conditions](Open32/src/GuardPath23.lean) and a [numerical certificate](Open32/src/CertPath23.lean). The [shared integer argument](../Chapter05/PrefixBase/src/PackedCert.lean) and [rank lemma](Open32/src/PackedRank.lean) convert the certificates to a statement about real rank. The [program lemma](Open32/src/EightGatePrograms.lean) supplies membership in a genuine output space.

## Verification

Run `python -B replay.py` and `python -B test_replay.py` here. The saved evidence comprises 147 reachable Lean sources, 137 producer elaboration receipts and 18 independently matched earlier sources, with some overlap. Ten imports are shared with [Chapter 5](../Chapter05/PrefixBase/src) and one with the [program model](../../StructureCompetition/Lean/StructureCompetition/PencilSelection/Program.lean). The independent review rebuilt and replayed PackedCert, PackedRank and Sec5All32. There are [32 individual axiom reports](Open32/Evidence/logs/AllEndpointAudit.log) and [five reports for the three rebuilt modules](Open32/Evidence/replay.log). The [producer](Open32/Evidence/SHA256SUMS) and [independent review](Open32/Evidence/AUDIT.SHA256SUMS) lists include some historical scripts outside this selection.

The [integer check](exact.py) walks the literal terms, computes polynomial coefficients by convolution and evaluates their gradients by reverse differentiation at the 57 integer sample points. It tests the three explicit matrices modulo 101. For the other 29 certificates it decodes the inverse and quotient, checks the digit bound and tests every entry of the integer identity `J R = I + 101 Q`. The independent arithmetic is a diagnostic. The Lean statements use the proved rank criterion and kernel reductions.

To compile the entire closure and run a separate kernel replay of each module, use `python -B replay.py --build Open32 --packages PATH`. The path must contain the pinned [Lake packages](../../StructureCompetition/Lean/lake-manifest.json) with Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Use Lean 4.37.1. The rebuild includes the additional endpoint probe file and works in an empty temporary directory.
