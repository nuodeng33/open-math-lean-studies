# Chapter 3 · The joint unit ideal theorem

The [Lean theorem](../TiedBigJobs/Lean/TiedBig/All.lean) `TiedBig.allUnits`
supplies all five unit ideal statements on the same lists used by the
[balanced chart](../TiedBigJobs/Lean/TiedBig/Words.lean).
The inputs comprise 57 rows in characteristic 31. Systems 002 and 003
cover the first pair of tests. Systems 020, 028 and 041 supply the three
remaining tests. The runner checks the original representations, including
the partition of 028, before checking the combined result.

The [combined run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52115220014/job/161179172594)
used Lean 4.37.1. It covers 384 distinct modules, 100 kernel batches and 51
declaration audits. The 128,437 declarations include 97,635 theorems. Each
of the 16 reported endpoints depends only on `propext`, `Classical.choice`
and `Quot.sound`. Counts include shared dependencies and overlap other packets.

The [index](Index.json) pins the [transcript](Receipt.b64) and its origin.
Run the following commands from the repository root to verify the archived
transcript against the sources and test rejection of altered evidence.

```sh
python3 -B MonographV2/TiedBigReceipts/replay.py
python3 -B MonographV2/TiedBigReceipts/test_replay.py
```

The [full build instructions](../TiedBigJobs/README.md) describe how to
repeat the compiler and kernel runs. Applying the theorem to all valuation
charts is a separate step in the parity argument.
