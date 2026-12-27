# From the original direction equations to the Q chart

The [Lean argument](../Octic185Bridge/FirstPeakOctic185Link.lean) first
excludes a normalized Q solution in characteristic 10007. Over a valued
field with that residue characteristic, a Q solution must have a pole in
at least one of the six base coordinates x, t, c, u, g and r. The other
direction coordinates need no integrality hypothesis.

The [joint run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52144366287)
used the [198-module parent](../Octic185Receipts/README.md), checked the
18 further inputs and audited their 256 declarations. All four
conclusions and 28 additional transcripts are pinned in the
[receipt](Bridge.b64) and [index](Index.json).

From the repository root, use the commands below to check the record
and exercise the rejection tests. The [source notes](../Octic185Bridge/README.md)
describe the fresh Lean check.

```sh
python3 -B MonographV2/Octic185BridgeReceipts/replay.py
python3 -B MonographV2/Octic185BridgeReceipts/test_replay.py
```
