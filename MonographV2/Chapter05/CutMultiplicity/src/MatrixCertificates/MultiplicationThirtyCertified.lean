module

public import MatrixCertificates.MultiplicationThirtyChecked
public import MatrixCertificates.MultiplicationThirtyBounds
public import MatrixCertificates.MultiplicationThirtyRoot

@[expose] public section

namespace MultiplicationBudget.Degree30

/-- In monomial coefficient coordinates every real target in the closed
2⁻⁵⁶-cube about X³⁰ is realized by the six-product chart. -/
theorem all_near_monomial (y : Vec) (hy : ∀ i, |target i - y i| ≤ eta) :
    ∃ p : Fin 35 → ℝ, chart p = y :=
  all_near_of_checks Checks.center Checks.jac Checks.slope Checks.row Checks.res y hy

end MultiplicationBudget.Degree30
#print axioms MultiplicationBudget.Degree30.all_near_monomial
