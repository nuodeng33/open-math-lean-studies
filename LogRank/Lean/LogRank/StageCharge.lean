module

public import LogRank.RoundWidths

/-! Budgets for a single restriction and the later density test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


theorem preparation_card (hb : 2 ≤ b) (hI : j ≤ b^c) (hK : k ≤ b^(keys d c)) :
    k*(k*j)+1 ≤ b^setup d c := by
  have hb' : 0 < b := by omega
  let e := keys d c + keys d (jump d c) + c
  have hw : k*(k*j) ≤ b^e := by
    apply le_trans (Nat.mul_le_mul hK (Nat.mul_le_mul hK hI))
    rw [← pow_add,← pow_add]
    have hh : keys d c ≤ keys d (jump d c) := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (jump_mono d c)) _
    exact Nat.pow_le_pow_right hb' (by unfold e; omega)
  apply le_trans (Nat.add_le_add hw (Nat.one_le_pow e b hb'))
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left _ hb).trans_eq (pow_succ _ _).symm

theorem log_polynomial (hb : 2 ≤ b) (hc : c ≤ b) (h : 1 ≤ n) (he : n ≤ b^c) :
    log (n:ℝ) ≤ (b:ℝ)^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  have hp : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hl : log (b:ℝ) ≤ b := (log_le_sub_one_of_pos (by linarith)).trans
    (sub_le_self _ zero_le_one)
  apply (log_le_log hn (by exact_mod_cast he : (n:ℝ) ≤ (b:ℝ)^c)).trans
  rw [log_pow,sq]
  exact mul_le_mul (by exact_mod_cast hc) hl (log_nonneg hp) (Nat.cast_nonneg _)

theorem setup_charge (hb : 2 ≤ b) (hc : setup d c ≤ b) (hI : j ≤ b^c)
    (hK : k ≤ b^(keys d c)) :
    1 + (↑(b^16):ℝ)^64 * log ((k:ℝ)*(k*j)+1) ≤ (b:ℝ)^1027 := by
  have h := log_polynomial hb hc (by omega : 1 ≤ k*(k*j)+1)
    (preparation_card hb hI hK)
  push_cast at h ⊢
  have hp : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have he : 1 ≤ (b:ℝ)^1026 := one_le_pow₀ (by linarith)
  rw [← pow_mul]
  calc
    _ ≤ 1+(b:ℝ)^(16*64)*(b:ℝ)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))
    _ ≤ _ := by
      rw [← pow_add,show 16*64+2 = 1026 by decide,pow_succ (b:ℝ) 1026]
      linarith only [he,mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (b:ℝ)^1026)]

end LogRank.Rounds
