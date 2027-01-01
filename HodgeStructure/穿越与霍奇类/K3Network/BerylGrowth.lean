import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KSBeryl

theorem start : 22000000 * 90^5 < Nat.choose 90 16 := by
  have h1 : Nat.choose 90 1 = 90 := Nat.choose_one_right _
  have h2 : Nat.choose 90 2 * 2 = Nat.choose 90 1 * 89 := Nat.choose_succ_right_eq 90 1
  have h3 : Nat.choose 90 3 * 3 = Nat.choose 90 2 * 88 := Nat.choose_succ_right_eq 90 2
  have h4 : Nat.choose 90 4 * 4 = Nat.choose 90 3 * 87 := Nat.choose_succ_right_eq 90 3
  have h5 : Nat.choose 90 5 * 5 = Nat.choose 90 4 * 86 := Nat.choose_succ_right_eq 90 4
  have h6 : Nat.choose 90 6 * 6 = Nat.choose 90 5 * 85 := Nat.choose_succ_right_eq 90 5
  have h7 : Nat.choose 90 7 * 7 = Nat.choose 90 6 * 84 := Nat.choose_succ_right_eq 90 6
  have h8 : Nat.choose 90 8 * 8 = Nat.choose 90 7 * 83 := Nat.choose_succ_right_eq 90 7
  have h9 : Nat.choose 90 9 * 9 = Nat.choose 90 8 * 82 := Nat.choose_succ_right_eq 90 8
  have h10 : Nat.choose 90 10 * 10 = Nat.choose 90 9 * 81 := Nat.choose_succ_right_eq 90 9
  have h11 : Nat.choose 90 11 * 11 = Nat.choose 90 10 * 80 := Nat.choose_succ_right_eq 90 10
  have h12 : Nat.choose 90 12 * 12 = Nat.choose 90 11 * 79 := Nat.choose_succ_right_eq 90 11
  have h13 : Nat.choose 90 13 * 13 = Nat.choose 90 12 * 78 := Nat.choose_succ_right_eq 90 12
  have h14 : Nat.choose 90 14 * 14 = Nat.choose 90 13 * 77 := Nat.choose_succ_right_eq 90 13
  have h15 : Nat.choose 90 15 * 15 = Nat.choose 90 14 * 76 := Nat.choose_succ_right_eq 90 14
  have h16 : Nat.choose 90 16 * 16 = Nat.choose 90 15 * 75 := Nat.choose_succ_right_eq 90 15
  omega

theorem sixteen {l : ℕ} (hl : 90 ≤ l) :
    22000000*l^5 < l.choose 16 := by
  induction l, hl using Nat.le_induction with
  | base => exact start
  | succ l hl ih =>
    have step : (l+1-16)*(l+1)^4 ≤ l^5 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [show 90+a+1-16 = 75+a by omega]
      ring_nf
      omega
    have grow : 22000000*(l+1)^5 * (l+1-16) ≤ 22000000*l^5*(l+1) := by
      have h := Nat.mul_le_mul_right (22000000*(l+1)) step
      nlinarith only [h]
    have e := Nat.choose_mul_succ_eq l 16
    exact Nat.lt_of_mul_lt_mul_right (show 22000000*(l+1)^5*(l+1-16) <
        (l+1).choose 16*(l+1-16) by
      rw [← e]
      exact grow.trans_lt (Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos _)))

theorem wedge {l k : ℕ} (hl : 90 ≤ l) (hk : l < 6*k) (hk' : 2*k ≤ l) :
    22000000*l^5 < l.choose k := by
  have hk₀ : 16 ≤ k := by omega
  clear hk
  induction k, hk₀ using Nat.le_induction with
  | base => exact sixteen hl
  | succ k _ ih =>
    exact lt_of_lt_of_le (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem spinor {l : ℕ} (hl : 89 ≤ l) :
    38000000*l^5 < 2^(l-1) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    have step : (l+1)^5 ≤ l^5*2 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
      ring_nf
      omega
    rw [show l+1-1 = (l-1)+1 by omega, pow_succ 2 (l-1)]
    nlinarith only [step,ih]

end KSBeryl