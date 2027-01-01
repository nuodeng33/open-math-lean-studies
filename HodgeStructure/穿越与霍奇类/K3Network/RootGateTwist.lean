import RootGateFull
import Mathlib.Data.Rat.Cast.Order

namespace KSRootGate

theorem line_choice (a f g : ℤ)
    (h : g = f + 1 + a) (d : ℤ) :
    (-d-1-f+g = 0 ∧ d-a=0 ∧ d+(a-2*(1+a)) = -2) ↔ d=a := by omega

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Update the marking and check both terms of the corrected central kernel. -/
theorem retag (β w T : V) (q : V →ₗ[ℚ] ℚ) (root : q w = -2) (half : q β = 1)
    (a : ℤ) (deg : q T = (a : ℚ)) :
    let T' := T + ((1 + a : ℤ) : ℚ) • w
    reflect (β+T) w q = β+T' ∧
      q T' = ((a-2*(1+a) : ℤ) : ℚ) ∧
      (∀ f g : ℤ, g = f + 1 + a →
        ∀ d : ℤ, (-d-1-f+g=0 ∧ d-a=0 ∧ d+(a-2*(1+a)) = -2) ↔ d=a) := by
  refine ⟨?_,?_, fun f g h => line_choice a f g h⟩
  · rw [reflect,map_add,half,deg,add_assoc,Int.cast_add,Int.cast_one]
  · rw [map_add,deg,map_smul,root,smul_eq_mul]
    push_cast
    ring

end KSRootGate