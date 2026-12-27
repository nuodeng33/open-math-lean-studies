# System 185 and the normalized Q chart

The bridge starts from the five individual ideal memberships checked in
`../Octic185Receipts/`. The original system uses 26 equations over
`ZMod 10007`. The chart uses the first eleven. The other fifteen are
quadratic products of the directions a, f, s, n, m.

The four files use the namespace
`MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185`.

- `FirstPeakOctic185Base` uses dual numbers to deduce the vanishing of the
  five directions from the five ideal memberships and the first eleven equations.
- `FirstPeakOctic185Rows` identifies each normalized matrix row modulo 10007
  with its original packed polynomial, with the Q coordinate in the last slot.
- `FirstPeakOctic185Pole` lifts inverses of the denominators, normalizes a
  nonzero direction by a coordinate of maximal valuation, and reduces the
  matrix into the residue field.
- `FirstPeakOctic185Link` equates the original word lists and uses the
  literal target theorem from `BReflection.OcticDirectRequiredTargets`.

The final claims are `excluded`, `no_normalized_Q_185`,
`no_integral_Q_185` and `pole_of_Q_185`. In a valued field with residue
characteristic 10007, a normalized Q solution must have a pole among
x, t, c, u, g, r. This is a statement about the Q chart. The P chart and
the unrestricted characteristic-zero exclusion have separate proofs.

## Inputs and replay

Use Python 3.11 or newer. From the repository root, check the pinned
parent receipt, all sources, the four bridge inputs, and their fourteen
additional Chapter 3 dependencies.

```sh
D=MonographV2/Octic185Bridge
python -B "$D/join.py" --rebuild-inputs
python -B "$D/test_join.py"
python -B "$D/join.py" --imports
```

The Linux job requires the exact original build cache identified by
`CACHE` in `join.py`. The workflow restores it without a fallback. Before
importing any cached object, the driver checks the old build identity,
198 source digests and compiled bundles, the 252 recorded transcripts and
21 declaration probes. It copies only the expected Lean files into a fresh
directory. All new objects are checked under the original zero-trust flags.
Four declaration audits and six official checker calls cover the 18 new
modules. The final checker call targets only the new endpoint. The complete
import graph is read again before the receipt is written.

```sh
python -B "$D/join.py" --cache "$RUNNER_TEMP/Q185checked" \
  --work "$RUNNER_TEMP/Q185bridge" --bin "$LEAN_BIN" \
  --packages "$PWD/StructureCompetition/Lean/.lake/packages"
```

## Offline receipt verification

Use the receipt digest from the successful job. Verification reads the
published sources, checks every before-and-after hash, and rechecks the
named conclusions and declaration and kernel transcripts. It needs no
object cache. The second command exercises rejection tests on the actual
receipt.

```sh
python -B "$D/join.py" --verify "$RECEIPT" --sha "$SHA"
python -B "$D/test_join.py" --verify "$RECEIPT" --sha "$SHA"
```

Only a verified `Reports/Bridge.b64` records a completed integration.
Source checks alone do not establish the linked conclusion.
