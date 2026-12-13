import Mathlib.Tactic

namespace MF25.CSixthQuartic

variable {K : Type*} [Field K] [CharZero K]

theorem infinite_constant (A H W : K)
    (h₁ : 12*A - 3*H/2 + 4*W = 0) (h₂ : 6*A + 18*W = 0)
    (h₃ : -4*A - H/2 - 8*W = 0) : A = 0 ∧ H = 0 ∧ W = 0 := by
  have hw : W = 0 := by linear_combination (4*h₂ - h₁ + 3*h₃)/44
  have ha : A = 0 := by linear_combination h₂/6 - 3*hw
  rw [ha, hw] at h₃
  exact ⟨ha, by linear_combination -2*h₃, hw⟩

theorem constant_sum (R S : K) (hr : R = -2) (he : 1 + R + S = 0) :
    S = 1 ∧ S + R ≠ 0 := by
  have hs : S = 1 := by linear_combination he - hr
  exact ⟨hs, by rw [hs, hr]; norm_num⟩

theorem sign_transfer (X Y C P Q S T : ℝ) (hx : X = C*P*S^2) (hy : Y = C*Q*T^2)
    (hc : C ≠ 0) (hs : S ≠ 0) (ht : T ≠ 0) : X*Y < 0 ↔ P*Q < 0 := by
  have hp : 0 < (C*S*T)^2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hc hs) ht)
  have he : X*Y = (C*S*T)^2*(P*Q) := by rw [hx, hy]; ring
  rw [he, mul_neg_iff]
  simp [hp, not_lt_of_ge hp.le]

#print axioms infinite_constant
#print axioms constant_sum
#print axioms sign_transfer

end MF25.CSixthQuartic
