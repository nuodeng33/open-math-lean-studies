# Checking the archived evidence

Run `python3 -B MonographV2/check_all.py --test` from the repository root with Python 3.12. Each packet also has a separate reader and a description of its original Lean proof or calculation. The [review job](../../.github/workflows/monograph-evidence.yml) invokes the top-level script from outside the checkout to check for hidden dependence on working directories. It verifies that tracked inputs remain unchanged.

The [top-level script](../check_all.py) reads the saved declaration audits and kernel logs. The current set includes the two pole masses and [the ordered degree](../OrderedConclusionReceipts/README.md), [the weighted curve](../NineKernelReceipts/README.md), [the general root equation](../PrefixKernelReceipts/README.md) and the applications to affine orbits, seven marked positions and [the two transitions](../PhysicalSupplementReceipts/README.md).

Each record links to its own build. Shared dependency counts overlap. Adding the row counts would overstate the number of distinct modules. The real density thresholds at budgets six, seven and eight remain open.
