# Chapter 5 · Adaptive preparation with prescribed counts

Given one admissible choice of disjoint sources in nested pivot sets, the [one-example theorem](../RollingQuota/QuotaRolling.lean) constructs a preparation through the last stage. The trace chooses its own eligible pivots as it advances. Their prescribed counts follow from the [capacity criterion](../SourceCapacity/README.md). The starting state, schedule, chronology, size bounds and lower bound on the scale remain hypotheses of the result.

The [verification packet](quota.b64) contains 22 strict compilation logs, 22 independent kernel logs and one declaration audit with 693 declarations, including 591 theorems. The proof uses 626 modules from [the limits build](../RemoteEvidence/README.md). The six named endpoints include `quota_choice`, `rolling_with_quotas`, `original_success_of_quotas` and `rolling_from_one_example`.

Run these commands from the repository root with Python 3.11 or later.

~~~sh
python -B MonographV2/Chapter05/RemoteEvidence/replay.py
python -B MonographV2/Chapter05/QuotaEvidence/replay.py
python -B MonographV2/Chapter05/QuotaEvidence/test_replay.py
~~~

For an inspectable copy of the decoded logs, append `--extract` and a new directory path to the quota replay command. The [build procedure](../RollingQuota/README.md) gives the exact Linux compilation steps. The compiler is Lean 4.37.1.
