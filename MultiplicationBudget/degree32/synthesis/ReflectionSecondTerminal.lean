import Mathlib.Tactic

namespace MF25.ReflectionSecondTerminal

variable {K : Type*} [Field K] [CharZero K]

theorem terminal (a b f s X U E h β q v p C D : K)
    (hf : 2*f/3 = 0) (hs : -f + 2*s = 0)
    (hu : U - X/2 = 0) (hx : -X/3 + 2*q*h/3 = 0)
    (he : -2*p*f/3 - E/3 + p^2*s = 0)
    (ha : -8*a - 2*f - 3*p*s + C*h = 0)
    (hb : -8*a + b - 2*f/3 - p*f - 2*p*s + E/2 + D*h = 0)
    (hβ : f*U - X*s - X^2/3 + q*h*X + v*h^2 + β/3 = 0) :
    f = 0 ∧ s = 0 ∧ E = 0 ∧ X = 2*q*h ∧ U = q*h ∧ β = -(2*q^2 + 3*v)*h^2 ∧
    (h = 0 → f = 0 ∧ s = 0 ∧ E = 0 ∧ X = 0 ∧ U = 0 ∧ a = 0 ∧ b = 0 ∧ β = 0) := by
  have hf0 : f = 0 := by linear_combination 3 * hf / 2
  have hs0 : s = 0 := by linear_combination (hs + hf0) / 2
  rw [hf0, hs0] at he
  have he0 : E = 0 := by linear_combination -3 * he
  have hx' : X = 2*q*h := by linear_combination -3 * hx
  rw [hx'] at hu
  have hu' : U = q*h := by linear_combination hu
  rw [hf0, hs0, hx'] at hβ
  have hβ' : β = -(2*q^2 + 3*v)*h^2 := by linear_combination 3 * hβ
  refine ⟨hf0, hs0, he0, hx', hu', hβ', ?_⟩
  intro hh
  rw [hf0, hs0, hh] at ha hb
  rw [he0] at hb
  have ha0 : a = 0 := by linear_combination -ha / 8
  have hb0 : b = 0 := by linear_combination hb - ha
  simp [hf0, hs0, he0, hx', hu', ha0, hb0, hβ', hh]

theorem even_order (l m : ℤ) (he : 2*l = 4*m) : Even l :=
  ⟨m, by omega⟩

#print axioms terminal
#print axioms even_order

end MF25.ReflectionSecondTerminal
