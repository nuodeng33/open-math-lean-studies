module

public import LogRank.StageCharge

/-! Converting logarithmic retention costs to the cell counts
and height bounds used by the communication theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


theorem log_base_floor : 1/2 ≤ log (2:ℝ) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  norm_num at h
  linarith

theorem budget_log (hb : 2 ≤ b) (he : k+1 ≤ m) :
    (b:ℝ)^k ≤ log ((2:ℝ)^(b^m)) := by
  rw [log_pow,Nat.cast_pow]
  have hp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hx : (b:ℝ)^k * 2 ≤ (b:ℝ)^m := by
    apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (b:ℝ)^k))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) he
  linarith only [hx,mul_le_mul_of_nonneg_left log_base_floor (by positivity : 0 ≤ (b:ℝ)^m)]

theorem to_cell_count (hb : 2 ≤ b) (hv : 0 < n) (hu : 0 < k)
    (h : log ((n:ℝ) / k) ≤ (b:ℝ)^1028) :
    n ≤ 2^(b^1201)*k := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast hu
  have he := h.trans (budget_log hb (by decide : 1028+1 ≤ 1201))
  rw [log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hk] at he
  exact_mod_cast he

theorem width_to_cap (hb : 2 ≤ b) (hc : c ≤ b) (h : n ≤ b^c) :
    n ≤ 2^(b^3) := by
  by_cases hz : n = 0
  · rw [hz]; exact Nat.zero_le _
  have ht := (log_polynomial hb hc (Nat.pos_of_ne_zero hz) h).trans
    (budget_log hb (by decide : 2+1 ≤ 3))
  have hn : 0 < (n:ℝ) := by positivity
  rw [log_le_log_iff hn (by positivity)] at ht
  exact_mod_cast ht

set_option exponentiation.threshold 10000 in
theorem height_to_cap (hb : 2 ≤ b) (hc : c ≤ b) (h : n ≤ b^c) :
    height n ≤ b^1201 := by
  apply (height_mono (width_to_cap hb hc h)).trans
  rw [height,Nat.log_pow (by decide : 1 < 2)]
  have hx : 1 ≤ b^3 := Nat.one_le_pow _ _ (by omega)
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 4 ≤ 1201))
  rw [show b^4 = b^3*b by ring]
  have h₁ := Nat.mul_le_mul_left (b^3) hb
  omega

set_option exponentiation.threshold 10000 in
theorem cost_to_cap (hb : 2 ≤ b) : 2^21*(b^1201)^7 ≤ b^8500 := by
  rw [← pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 21))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end LogRank.Rounds
