# System 193 · Four coordinates in the original ideal

The first eleven equations force the coordinates **b, w, g and r** to vanish in every commutative algebra over the field with 31 elements. The coordinate positions in the input are 10, 9, 8 and 7, counted from zero. The theorem applies to algebras with nilpotent elements.

The [Lean endpoint](../Short193/Lean/NW193T/Final.lean) proves four ideal memberships with the ten additional quadratic products. The [quotient argument](../Short193/Lean/S193/FirstEleven.lean) removes those products. The theorem `direct_original` gives all four memberships in the ideal of the first eleven equations, and `obstruction193` applies them to a solution. This step resolves one direction system in the ordered degree calculation. The parity sums require further arguments.

## Evidence

The [recorded run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52103742594/job/161122605525) used Lean 4.37.1 on Linux. Its 98 modules were checked in 25 kernel batches. The audit counts 77,496 declarations, including 54,289 theorems. The six endpoint reports use only `propext`, `Classical.choice` and `Quot.sound`.

The [index](Index.json) pins the complete [compressed transcript](Receipt.b64), the input digest, the toolchain, the proof driver and all six goals. The SHA-256 digest of the receipt is `03d76d199c27bd7fc272a2b92133b6db88a411d0aa30623cee464b6f61a78d7c`. The repository copy remains usable after the hosted artifact expires.

## Recheck the transcript

Run these commands at the repository root.

~~~sh
python3 -B MonographV2/Short193Receipts/replay.py
python3 -B MonographV2/Short193Receipts/test_replay.py
~~~

The first command reconstructs the 98 source files against the pinned plan, checks the ReviewB equations and verifies the receipts, all import hashes, kernel transcripts, declaration counts and axiom reports. The second command checks rejection of altered inputs and logs. For a new native build follow the [Linux instructions](../Short193/README.md).
