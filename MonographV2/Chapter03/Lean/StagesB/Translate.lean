module

public import StagesB.BiJet
public import Mathlib.Algebra.Polynomial.Derivative

/-! Translation Z ↦ Z+sη+tε in the two-direction square-zero algebra.
The mixed component contains the undivided second derivative. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 2200000

variable {R : Type} [CommRing R] (s t : R)

def shift (q : D₂ R[X]) := quad
  (p₀ q)
  (p₁ q + C s * derivative (p₀ q))
  (p₂ q + C t * derivative (p₀ q))
  (p₃ q + C t * derivative (p₁ q) + C s * derivative (p₂ q) +
    C s * C t * derivative (derivative (p₀ q)))

def slide : D₂ R[X] →+* D₂ R[X] where
  toFun := shift s t
  map_zero' := by apply quad_ext <;> simp [shift]
  map_one' := by apply quad_ext <;> simp [shift]
  map_add' a b := by
    apply quad_ext <;> simp [shift] <;> ring
  map_mul' a b := by
    apply quad_ext <;> simp [shift,derivative_mul] <;> ring

lemma slide_eq (q : D₂ R[X]) : slide s t q = shift s t q := rfl

lemma inverse_slide (q : D₂ R[X]) : slide (-s) (-t) (slide s t q) = q := by
  apply quad_ext <;> simp [slide_eq,shift,derivative_mul]
  ring

lemma slide_scalar (a : R) :
    slide s t (quad (C a) 0 0 0) = quad (C a) 0 0 0 := by
  apply quad_ext <;> simp [slide_eq,shift]

end
end MultiplicationBudget.StagesB
