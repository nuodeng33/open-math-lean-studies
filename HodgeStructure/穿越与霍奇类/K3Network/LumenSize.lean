import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace KSLumen

theorem line_count {a : ℕ} (ha : 90 ≤ a) :
    let b := (a-2)/2
    let c := (a-12)/2
    (a + 4 - b - c ≤ 12) ∧ (a + 6 - b - c ≤ 14) ∧ b+c+1 < a := by
  dsimp
  omega

theorem start : 4608*90*90 < Nat.choose 90 5 := by
  have h1 : Nat.choose 90 1 = 90 := Nat.choose_one_right _
  have h2 : Nat.choose 90 2 * 2 = Nat.choose 90 1 * 89 := Nat.choose_succ_right_eq 90 1
  have h3 : Nat.choose 90 3 * 3 = Nat.choose 90 2 * 88 := Nat.choose_succ_right_eq 90 2
  have h4 : Nat.choose 90 4 * 4 = Nat.choose 90 3 * 87 := Nat.choose_succ_right_eq 90 3
  have h5 : Nat.choose 90 5 * 5 = Nat.choose 90 4 * 86 := Nat.choose_succ_right_eq 90 4
  omega

theorem fifth {m : ℕ} (hm : 90 ≤ m) : 4608*m*m < m.choose 5 := by
  induction m, hm using Nat.le_induction with
  | base => exact start
  | succ m hm ih =>
    have hr := Nat.choose_mul_succ_eq m 5
    have hm4 : m+1-5+4=m := by omega
    have step : (m+1)*(m+1-5) ≤ m*m := by
      nlinarith
    have hp := Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos m)
    have hq := Nat.mul_le_mul_left (4608*(m+1)) step
    exact Nat.lt_of_mul_lt_mul_right (show 4608*(m+1)*(m+1)*(m+1-5)<(m+1).choose 5*(m+1-5) by
      rw [← hr]
      nlinarith)

theorem fifth_le {m k : ℕ} (hk : 5 ≤ k) (hu : k ≤ m/2) :
    m.choose 5 ≤ m.choose k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem spin_size {l : ℕ} (hl : 89 ≤ l) : 2048*l*l < 2^(l-1) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [show l+1-1 = (l-1)+1 by omega, pow_succ]
    nlinarith

end KSLumen