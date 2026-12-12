import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.QuarterKOrbit

variable {F : Type*} [Field F] {A B U V G H X Y X' Y' z : F}

/-- The second equation forces X to be nonzero and fixes its square at each slope. -/
theorem normalize (hb : B ≠ 0) (e : X*(U*X + V*Y) = B) :
    X ≠ 0 ∧ X^2*(U + V*(Y/X)) = B := by
  have hx : X ≠ 0 := fun h => hb (by rw [← e, h, zero_mul])
  refine ⟨hx, ?_⟩
  rw [← e]
  field_simp

theorem slope_equation (hb : B ≠ 0) (e₁ : G*X^2 + H*Y^2 = A)
    (e₂ : X*(U*X + V*Y) = B) :
    X ≠ 0 ∧ (B*H)*(Y/X)^2 - A*V*(Y/X) + (B*G - A*U) = 0 := by
  have hx := (normalize hb e₂).1
  refine ⟨hx, ?_⟩
  rw [← e₁, ← e₂]
  field_simp
  ring

theorem recover (hb : B ≠ 0) (hz : (B*H)*z^2 - A*V*z + (B*G - A*U) = 0)
    (hs : X^2*(U + V*z) = B) :
    X ≠ 0 ∧ G*X^2 + H*(X*z)^2 = A ∧ X*(U*X + V*(X*z)) = B := by
  have he : X*(U*X + V*(X*z)) = B := by linear_combination hs
  refine ⟨(normalize hb he).1, ?_, he⟩
  apply mul_left_cancel₀ hb
  linear_combination X^2*hz + A*hs

/-- Using only the second equation, equal slopes mean the same orbit under
simultaneous negation. This includes the case of characteristic two. -/
theorem same_orbit_iff (hb : B ≠ 0)
    (e : X*(U*X + V*Y) = B) (e' : X'*(U*X' + V*Y') = B) :
    ((X' = X ∧ Y' = Y) ∨ (X' = -X ∧ Y' = -Y)) ↔ Y'/X' = Y/X := by
  obtain ⟨hx, hs⟩ := normalize hb e
  obtain ⟨hx', hs'⟩ := normalize hb e'
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · intro h
    rw [h] at hs'
    have hn : U + V*(Y/X) ≠ 0 := fun h0 => hb (by rw [← hs, h0, mul_zero])
    have he : X'^2 = X^2 := mul_right_cancel₀ hn (hs'.trans hs.symm)
    have hy := (eq_div_iff hx').mp h.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp | hm
    · exact Or.inl ⟨hp, by rw [← hy, hp, div_mul_cancel₀ _ hx]⟩
    · exact Or.inr ⟨hm, by rw [← hy, hm, mul_neg, div_mul_cancel₀ _ hx]⟩

#print axioms normalize
#print axioms slope_equation
#print axioms recover
#print axioms same_orbit_iff

end MF25.QuarterKOrbit
