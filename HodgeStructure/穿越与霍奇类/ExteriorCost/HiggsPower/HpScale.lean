import HpArc

namespace HiggsPower

theorem gap (e n d j : ℕ) (hn : 0 < n) (h : n*d=12*e) :
    (2*e ≤ n*j ∧ n*j ≤ 3*e) ↔ d ≤ 6*j ∧ 4*j ≤ d := by
  have a : n*d ≤ n*(6*j) ↔ d ≤ 6*j := Nat.mul_le_mul_left_iff hn
  have b : n*(4*j) ≤ n*d ↔ 4*j ≤ d := Nat.mul_le_mul_left_iff hn
  rw [← a,← b,h,Nat.mul_left_comm n 6,Nat.mul_left_comm n 4]
  omega

theorem mirror (e n d j : ℕ) (hn : 0 < n) (h : n*d=12*e) (hj : j < d) :
    (9*e ≤ n*j ∧ n*j ≤ 10*e) ↔ d ≤ 6*(d-j) ∧ 4*(d-j) ≤ d := by
  have jj : n*j < 12*e := h ▸ Nat.mul_lt_mul_of_pos_left hj hn
  rw [← gap e n d (d-j) hn h,Nat.mul_sub,h]
  omega

theorem see (e n d j : ℕ) (he : 0 < e) (hn : 0 < n) (h : n*d=12*e) (hj : j < d) :
    Visible e (n*j) ↔ ¬(d ≤ 6*j ∧ 4*j ≤ d) ∧ ¬(d ≤ 6*(d-j) ∧ 4*(d-j) ≤ d) := by
  have jj : n*j < 12*e := h ▸ Nat.mul_lt_mul_of_pos_left hj hn
  rw [arc e _ he jj,gap _ _ _ _ hn h,mirror _ _ _ _ hn h hj]

end HiggsPower
