module

public import LogRank.DawnDepth

/-! Integral scales for a square number of precision stages. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Real

theorem scales_of_log {r : ℕ} (h : 2^60 ≤ log (2+log ((r:ℝ)+1))) :
    ∃ z₀ n p : ℕ, 8 ≤ z₀ ∧ n = z₀^2 ∧ 40 ≤ p ∧ 2^(4096*n) ≤ p ∧
      2^(2^40*n^2) ≤ p ∧ sqrt (log (2 + log ((r:ℝ)+1))) ≤ 2^26 * (n:ℝ) ∧
      Rollover.power (capacity n) p ≤ r := by
  let J := 2 + log ((r:ℝ)+1)
  have hJ : 0 < J := add_pos_of_pos_of_nonneg (by norm_num) (log_nonneg (by simp))
  obtain ⟨z,hz,hl,hu⟩ := Dawn.fourth (S := log J) (by rw [show (2:ℝ)^48*8^4 = 2^60 by norm_num]; exact h)
  let n := z^2
  have hn : 1 ≤ n := one_le_pow₀ (by omega : 1 ≤ z)
  have he : (z:ℝ)^4 = (n:ℝ)^2 := by
    unfold n
    rw [Nat.cast_pow,← pow_mul]
  rw [he] at hl hu
  have hs : sqrt (log J) ≤ 2^26*(n:ℝ) := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul]
    exact hu
  obtain ⟨p,hp,hm,hd,hc,ht⟩ := Dawn.depth hn hJ hl
  exact ⟨z,n,p,hz,rfl,hp,hm,hd,hs,Dawn.power_le hp hc ht⟩

theorem scales {r : ℕ} (h : exp (exp 129) ≤ log ((r:ℝ)+1)) :
    ∃ z₀ n p : ℕ, 8 ≤ z₀ ∧ n = z₀^2 ∧ 40 ≤ p ∧ 2^(4096*n) ≤ p ∧
      2^(2^40*n^2) ≤ p ∧ sqrt (log (2 + log ((r:ℝ)+1))) ≤ 2^26 * (n:ℝ) ∧
      Rollover.power (capacity n) p ≤ r := by
  apply scales_of_log
  simpa only [show (2:ℝ)^48*8^4 = 2^60 by norm_num] using Dawn.large_log h

end LogRank.Oriole
