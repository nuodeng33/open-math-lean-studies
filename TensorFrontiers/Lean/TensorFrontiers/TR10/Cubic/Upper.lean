module

public import TensorFrontiers.TR10.Cubic.Upper.Cofactors

/-!
Finite cochain certificates for the ordinary cubic degeneration.

* `Upper.border_of_jets` passes from degree-three coefficient identities to
  entrywise convergence in the original definition of border rank.
* `Upper.Primitives.upper` deduces those identities from local primitive frames.
* `Upper.Data.upper`, `Upper.Data.supported`, `Upper.Data.entry` and
  `Upper.Data.ring_trace` use the same finite input, with one auxiliary
  coordinate per tetrahedral label.
* `Upper.Circuits.balanced` checks the signed-minor identity. `Upper.Data.three_entries`
  supplies the three nonzero readouts from one nonzero edge cup sum.
-/
