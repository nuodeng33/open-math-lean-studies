module

public import LogRank.OriolePlan
public import LogRank.RolloverLeading

/-! Select the largest integral fourth-power scale below the available logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Real

namespace Dawn

theorem large_log {L : ℝ} (h : exp (exp 129) ≤ L) :
    (2:ℝ)^48*8^4 ≤ log (2+L) := by
  have hl : 0 < L := (exp_pos _).trans_le h
  have hh : (2:ℝ)^60 ≤ exp 129 := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  rw [show (2:ℝ)^48*8^4 = 2^60 by norm_num]
  exact hh.trans ((le_log_iff_exp_le (by positivity)).mpr
    (h.trans (le_add_of_nonneg_left (by norm_num))))

theorem fourth {S : ℝ} (hS : (2:ℝ)^48*8^4 ≤ S) :
    ∃ z : ℕ, 8 ≤ z ∧ (2:ℝ)^48*(z:ℝ)^4 ≤ S ∧ S ≤ (2:ℝ)^52*(z:ℝ)^4 := by
  classical
  have hex : ∃ u : ℕ, S < (2:ℝ)^48*(u:ℝ)^4 := by
    obtain ⟨u,hu⟩ := exists_nat_gt S
    have hu₁ : 1 ≤ (u:ℝ) := (le_trans (by norm_num) hS).trans hu.le
    refine ⟨u,hu.trans_le ?_⟩
    exact (le_self_pow₀ hu₁ (by decide : (4:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hu := Nat.find_spec hex
  have h₈ : 8 < Nat.find hex := by
    by_contra! hs
    have hv : (Nat.find hex:ℝ) ≤ 8 := by exact_mod_cast hs
    exact hu.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hv 4) (by positivity)).trans hS)
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have h₀ : 8 ≤ z := by omega
  refine ⟨z,h₀,le_of_not_gt (Nat.find_min hex (m := z) (by omega)),hu.le.trans ?_⟩
  rw [hz,Nat.cast_succ]
  have hz₁ : (8:ℝ) ≤ z := by exact_mod_cast h₀
  have hm : (z:ℝ)+1 ≤ 2*(z:ℝ) := by linarith only [hz₁]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hm 4) (by positivity))
  rw [mul_pow,← mul_assoc,← pow_add]

end Dawn

end LogRank.Oriole
