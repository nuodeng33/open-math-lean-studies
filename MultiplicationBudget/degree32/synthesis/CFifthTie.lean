import Mathlib.Tactic

namespace MF25.CFifthTie

variable {K : Type*} [Field K] [CharZero K]

theorem first_system (D A V X : K) (hd : D ≠ 0)
    (ha : 6*A + 12*A*V + 11*D - 6*D*V = 0)
    (hx : X = A*V + 3*(A+D)/2) (hv : 24*V - 4 = 0) :
    A = -5*D/4 ∧ X ≠ A*V := by
  have hv' : V = 1/6 := by linear_combination hv / 24
  rw [hv'] at ha
  have ha' : A = -5*D/4 := by linear_combination ha / 8
  refine ⟨ha', ?_⟩
  intro he
  apply hd
  linear_combination 8*(hx - he)/3 + 4*ha'

theorem second_system (S V X R : K)
    (h₁ : 5 - 6*S + 12*V + 12*X = 0)
    (h₂ : -5 - 12*S - 8*V + 8*X = 0)
    (h₃ : 5 + 108*S + 72*V + 48*X - 6*R - 24*S^2 + 144*S*V = 0) :
    V = -S/2 - 25/48 ∧ X = S + 5/48 ∧ R = -16*S^2 + 15*S/2 - 55/12 := by
  have hv : V = -S/2 - 25/48 := by linear_combination h₁/24 - h₂/16
  have hx : X = S + 5/48 := by linear_combination h₁/24 + h₂/16
  rw [hv, hx] at h₃
  exact ⟨hv, hx, by linear_combination -h₃/6⟩

theorem quadratic (S V X R : K)
    (h₁ : 5 - 6*S + 12*V + 12*X = 0)
    (h₂ : -5 - 12*S - 8*V + 8*X = 0)
    (h₃ : 5 + 108*S + 72*V + 48*X - 6*R - 24*S^2 + 144*S*V = 0)
    (he : 3*(5+8*V)/16 = -(6/5)*(20*X-R)/2) :
    1536*S^2 + 1080*S + 665 = 0 := by
  obtain ⟨hv, hx, hr⟩ := second_system S V X R h₁ h₂ h₃
  rw [hv, hx, hr] at he
  linear_combination 160 * he

#print axioms first_system
#print axioms second_system
#print axioms quadratic

end MF25.CFifthTie
