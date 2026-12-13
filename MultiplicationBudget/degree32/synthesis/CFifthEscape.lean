import Mathlib.Tactic

namespace MF25.CFifthEscape

variable {K : Type*} [Field K] [CharZero K]

theorem escape (A D R V X : K) (hv : V = 1/6) (hr : R = 0)
    (h₁ : 24*A*V - 12*A - 3*D*R + 48*D*V - 4*D - 3*R + 8*V + 24*X = 0)
    (h₂ : -8*A*V - 12*A - 12*D - 3*R + 16*V + 8*X - 2 = 0) :
    A = 1/48 - 5*D/4 ∧ X = -7*D/12 - 7/144 ∧
      (X = A*V → A = 7/36 ∧ D = -5/36 ∧
        -(12*A - 48*D*V + 8*D + 3*R - 16*V)/8 + 9*D*V/4 = -1/96) := by
  rw [hv, hr] at h₁ h₂
  have ha : A = 1/48 - 5*D/4 := by linear_combination (h₁ - 3*h₂)/32
  have hx : X = -7*D/12 - 7/144 := by
    rw [ha] at h₁
    linear_combination h₁/24
  refine ⟨ha, hx, ?_⟩
  intro he
  rw [hx, ha, hv] at he
  have hd : D = -5/36 := by linear_combination -8*he/3
  rw [ha, hd, hv, hr]
  norm_num

theorem first_nonzero : (3 : K)*(1/8 - 3) ≠ 0 := by norm_num

theorem second_value :
    let x : K := 1/8
    let z := 2*(-5*x/4 - 3/4)*(-5*x/4 - 3/4) -
      x*(-3*(24-24)/8 - x*(24-12)/4 + x^2*24/8)
    z = 431/256 ∧ z ≠ 0 := by
  norm_num

#print axioms escape
#print axioms first_nonzero
#print axioms second_value

end MF25.CFifthEscape
