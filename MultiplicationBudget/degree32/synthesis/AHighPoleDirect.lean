import Mathlib.Tactic

namespace MF25.AHighPoleDirect

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem cancel_weights (p q x B U W : K) (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : p * (U/16 - B*x*(x-1/4)) = 0)
    (hw : q * (W/16 - B*x*(x-1/4)) = 0) :
    U/16 = B*x*(x-1/4) ∧ W/16 = B*x*(x-1/4) :=
  ⟨sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hp),
    sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hq)⟩

theorem bezout (x : K) :
    ((16128*x^2 - 4176*x + 804)/79) * ((x-1/4)*(-1 + 8*x - 64*x^2)) +
    ((-43008*x^2 + 8448*x - 1952)/79) *
      ((x^2 - x + 1/8)/2 + (1/4 - 3*x/2)*16*x*(x-1/4)) = 1 := by
  ring

theorem vanishing (x B U W : K)
    (hu : U/16 = B*x*(x-1/4)) (hw : W/16 = B*x*(x-1/4))
    (h₁ : (1/4-x)*B + (1/4-2*x)*(U+W) = 0)
    (h₂ : (x^2-x+1/8)*(U+B/2) + (-x^2-x/2+1/8)*W = 0) :
    B = 0 ∧ U = 0 ∧ W = 0 := by
  have hU : U = 16*B*x*(x-1/4) := by linear_combination 16 * hu
  have hW : W = 16*B*x*(x-1/4) := by linear_combination 16 * hw
  rw [hU, hW] at h₁ h₂
  have hg₁ : B * ((x-1/4)*(-1 + 8*x - 64*x^2)) = 0 := by linear_combination h₁
  have hg₂ : B * ((x^2 - x + 1/8)/2 + (1/4 - 3*x/2)*16*x*(x-1/4)) = 0 := by
    linear_combination h₂
  have hb : B = 0 := by
    linear_combination ((16128*x^2 - 4176*x + 804)/79) * hg₁ +
      ((-43008*x^2 + 8448*x - 1952)/79) * hg₂ - B * bezout x
  exact ⟨hb, by simpa [hb] using hU, by simpa [hb] using hW⟩

#print axioms cancel_weights
#print axioms bezout
#print axioms vanishing

end MF25.AHighPoleDirect
