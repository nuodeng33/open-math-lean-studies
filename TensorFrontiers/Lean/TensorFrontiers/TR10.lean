module

public import TensorFrontiers.TR10.Concrete
public import TensorFrontiers.TR10.Stability.Every
public import TensorFrontiers.TR10.Competition
public import TensorFrontiers.TR10.HighDegree
public import TensorFrontiers.TR10.Binding
public import TensorFrontiers.TR10.Cubic.Upper
public import TensorFrontiers.TR10.Cubic.Upper.Lanes

/-!
TR-10, complex border Comon.

* `TensorFrontiers.TR10.answer` states the negated universal equality with
  both least ranks and the entrywise limits written explicitly.
* `TensorFrontiers.TR10.least_rank_gap` gives the concise cubic and the
  numerical range of its two ranks.
* `TensorFrontiers.TR10.Concrete.ranks` proves this directly for the named
  rational cubic with its 9215 explicit coordinates.
* `TensorFrontiers.TR10.Stability.every_dimension` gives a concise rational
  counterexample of minimal border rank in every dimension at least 9215.
* `TensorFrontiers.TR10.Cubic.Instance.counterexample` names the uncompressed
  tensor defined by the signed face and edge tables.
* `TensorFrontiers.TR10.finite_ordinary_advantage` compares uniform errors
  in the two dictionary models.
* `TensorFrontiers.TR10.symBorder_of_le_order` proves the positive range
  and `symBorder_of_contractionMinor` gives another sufficient condition.
-/
