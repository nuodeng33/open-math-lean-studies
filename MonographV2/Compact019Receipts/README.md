# System 019 · A proof on the original equations

The eleven polynomials in the balanced main system generate the unit ideal
in the polynomial ring over the field of 31 elements on
`d, x, f, h, v, u, t, s, r, c`, in this order. Consequently, there is no
common zero in any extension field. This calculation imposes no auxiliary
hyperplane or inverse equation.

The [source plan](../Compact019/Plan.json) specifies the full 1,160-module
derivation. Its [terminal module](Lean/NW019T/Final.lean) proves the following theorem.

```text
MultiplicationBudget.BReflection.TransferWide.System019.sys019_reflection_balanced_complete_main_unit_ideal
```

The compiler checks both encodings of the generators. The verifier compares
each with all 1,305 nonzero terms of the original [ReviewB
input](../../Monograph/ABC/ReviewB/bases.json.xz). The [identity
`ReviewCut.inputs_equal`](Lean/NW019T/Prepare.lean) changes the conclusion to the original ordered
list. The final membership is `Enlarged.Dictionary.cut_unit_ideal`.

## Evidence

The [first run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52090571628/job/161068158090)
exhausted the time budget during independent replay. The
[completed job](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52090571628/job/161180983803)
checked the retained checkpoints against the compiler, input and object
hashes before continuing. The completed Lean 4.37.1 transcript includes

* 1,160 strict compilations and 65 audits of 340,317 declarations, including
  252,271 theorems
* 146 kernel batches and a final stock checker invocation for the two
  `NW019T` modules
* Only `propext`, `Classical.choice` and `Quot.sound` at the endpoint

The verifier also compares both linked Lean files with the archived bytes.
The [index](Index.json) records the external hashes of the [transcript](all.b64)
and its download archive. The following checks validate the saved evidence
and exercise rejection of modified records.

```sh
python3 -B MonographV2/Compact019Receipts/replay.py
python3 -B MonographV2/Compact019Receipts/test_replay.py
```

For a fresh compiler and kernel run, use the [source
instructions](../Compact019/README.md). The [direct
approach](../Direct019/README.md) is an alternate construction.
The reduction from the valuation charts to these equations requires
separate arguments.
