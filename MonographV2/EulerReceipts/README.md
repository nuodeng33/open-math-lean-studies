# Euler calculation on the plane union

The [declaration audit](Euler/Accepted.json) covers all twelve additional modules. The stock checker replayed their 160 declarations, including 106 theorem entries. The earlier [1,079-module proof](../SectionKernelReceipts/README.md) supplies exactly the same parent objects. The combined graph has 1,091 modules. This check also verifies the axiom reports of seven named results.

The [index formula](../EulerExtension/Lean/EulerIndex481.lean) and the [vanishing of all relative pullbacks](../EulerExtension/Lean/EulerPullback481.lean) apply to the actual bundle. The latter statement assumes even ordered degree. The index calculation allows a trivial target group. No claim of existence or uniqueness of a Thom class is required.

Use `python -B replay.py` to validate the [archived files](Index.json) and `python -B test_replay.py` for the rejection tests. The [build](../../.github/workflows/euler-extension.yml) and the [proof checker](../EulerExtension/euler.py) are separate from offline validation.
