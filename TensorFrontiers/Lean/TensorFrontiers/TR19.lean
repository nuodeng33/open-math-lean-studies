module

public import TensorFrontiers.TR19.Answer
public import TensorFrontiers.TR19.Competition
public import TensorFrontiers.TR19.Examples
public import TensorFrontiers.TR19.Extension
public import TensorFrontiers.TR19.Isolation.Certificate
public import TensorFrontiers.TR19.Odd
public import TensorFrontiers.TR19.Reduction
public import TensorFrontiers.TR19.Selector
public import TensorFrontiers.TR19.Xor.Table

/-!
TR-19, sharp real rank-one approximation ratios.

* `TensorFrontiers.TR19.solve` returns integers and rational numbers.
* `TensorFrontiers.TR19.answer` proves uniqueness of the squared value and both
  extremal characterizations for every format in the problem.
* `TensorFrontiers.TR19.entrywise` spells out the contraction and both inequalities.
* `TensorFrontiers.TR19.Isolation.tr19` provides a second isolating interval
  derived from the actual projected polynomials.
* `TensorFrontiers.TR19.Small.exact_xor` and `Small.periodic` give direct formulas.
* `TensorFrontiers.TR19.Xor.table` gives the value in 206 small four-mode formats.
* `TensorFrontiers.TR19.Hopf.Many.zero_property` proves the finite product parity test.
* `TensorFrontiers.TR19.competition` gives strict finite dictionary gaps and
  quantitative convergence from the same certificate.
-/
