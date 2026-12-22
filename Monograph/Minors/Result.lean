module

public import Minors.Derivative
public import Minors.Sample16
public import Minors.Sample20
public import Minors.Sample24

/-! The residues in classification.md are for the coefficient
minor, not the determinant measured at the evaluation nodes. -/
@[expose] public section

namespace MultiplicationBudget.Rank32.Minors

def residue : Shape → F
  | .square16 => 48
  | .product20 => 30
  | .product24 => 59

theorem coefficient_minor_mod (s : Shape) : ((intJac s).det : F) = residue s := by
  have hi : (36:F)*87 = 1 := by decide +kernel
  calc
    _ = 36*(87*((intJac s).det:F)) := by rw [← mul_assoc,hi,one_mul]
    _ = 36*(jac s F).det := by rw [intJac_mod]
    _ = _ := by
      cases s
      · rw [Sample16.sampled]; decide +kernel
      · rw [Sample20.sampled]; decide +kernel
      · rw [Sample24.sampled]; decide +kernel

/-- Ordered columns 0,…,28,31,…,34 of the 35 weights, using
all monomial coefficients of degrees 0,…,32 in increasing order. -/
theorem manuscript_minor (s : Shape) :
    ∃ z : ℤ, (LinearMap.toMatrix' (fderiv ℝ (coordinates s) 0).toLinearMap).det = (z:ℝ) ∧
      (z:F) = residue s := by
  refine ⟨(intJac s).det,?_,coefficient_minor_mod s⟩
  rw [intJac_is_derivative,← RingHom.map_det]
  rfl

end MultiplicationBudget.Rank32.Minors
