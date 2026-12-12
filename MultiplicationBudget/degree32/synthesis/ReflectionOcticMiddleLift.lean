import Mathlib.Tactic

namespace MF25.ReflectionOcticMiddleLift

variable {K : Type*} [Field K] [CharZero K]

/-- The implications use no specialization of p, so include p = -4/3. -/
theorem middle_lift (a b f s x u e h β p : K)
    (hf : 2*f/3 = 0)
    (hu : u - x/2 = 0)
    (hx : -x/3 - 2*h/3 = 0)
    (he : -2*p*f/3 - e/3 + p^2*s = 0)
    (hs : -f + 2*s = 0)
    (ha : -8*a - 3*p*s - 2*f + p*h = 0)
    (hb : -8*a + b - 2*f/3 - p*f - 2*p*s + e/2 + h*(4/3 + 2*p/3) = 0)
    (hq : f*u - x*s - x^2/3 - h*x - h^2 + β/3 = 0) :
    f = 0 ∧ s = 0 ∧ e = 0 ∧ x = -2*h ∧ u = -h ∧ β = h^2 ∧
    (h = 0 → a = 0 ∧ b = 0) := by
  have hf0 : f = 0 := by linear_combination 3 * hf / 2
  have hs0 : s = 0 := by linear_combination (hs + hf0) / 2
  rw [hf0, hs0] at he
  have he0 : e = 0 := by linear_combination -3 * he
  have hx' : x = -2*h := by linear_combination -3 * hx
  rw [hx'] at hu
  have hu' : u = -h := by linear_combination hu
  rw [hf0, hs0, hx'] at hq
  have hβ : β = h^2 := by linear_combination 3 * hq
  refine ⟨hf0, hs0, he0, hx', hu', hβ, ?_⟩
  intro hh
  rw [hf0, hs0, hh] at ha hb
  rw [he0] at hb
  exact ⟨by linear_combination -ha / 8, by linear_combination hb - ha⟩

/-- Multiplication by H avoids any need to divide by H or x. -/
theorem eta_identity (η H x T f : K) (hη : η = H*x)
    (he : -H*x^2/6 - T*x + 2*f/3 = 0) :
    -η^2 - 6*T*η + 4*f*H = 0 := by
  rw [hη]
  linear_combination 6 * H * he

#print axioms middle_lift
#print axioms eta_identity

end MF25.ReflectionOcticMiddleLift
