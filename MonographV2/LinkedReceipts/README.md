# From ideal membership to the first eleven equations

[The original obstruction for system 177](../LinkedEnds/Lean/FirstResidue177End.lean) applies over any commutative algebra over $\mathbb{Z}/10007$. If the first eleven equations vanish, so do coordinates 0, 1, 7, 9 and 10. The proof uses the five ideal memberships and the square-zero argument. It does not require the coefficient ring to be a field.

The [claim record](Index.json) identifies the theorem and its direct proof dependencies. Its [three-module receipt](Evidence/177.b64) includes the strict compiler logs, independent kernel logs and the complete declaration audit. The [inventory](Evidence/177-companions.b64) binds the companion files for the [84 previously verified modules](../SplitReceipts/Evidence/177.b64). The three new modules extend the proof of this system and leave the system count unchanged.

Run `python3 -B MonographV2/LinkedReceipts/replay.py --test` from the repository root. The command reconstructs the input map, checks both packets and the earlier proof, and tests rejection of 12 changes. A new Lean build uses [the pinned driver](../LinkedEnds/README.md) on a host with the original split build.
