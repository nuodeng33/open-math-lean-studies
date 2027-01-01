module

public import LogRank.PaneFlowBase

/-! A finite number of dyadic bands suffices for both spectra. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {K e : ℕ}

theorem big (hK : 2^256 ≤ K) : 1024 ≤ (K : ℝ) := by
  exact_mod_cast (show 1024 ≤ K from (by decide : 1024 ≤ 2^256).trans hK)

theorem e_le (he : e^8 ≤ K) : e ≤ K := by
  by_cases h : e = 0
  · simp [h]
  exact (Nat.le_self_pow (by decide : 8 ≠ 0) e).trans he

private theorem fourth (n : ℕ) (hn : 64 ≤ n) : (n+1)^4 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 8 * (n + 1 + 1) ≤ 9 * (n + 1) := by omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^4)
    rw [← mul_pow]
    apply (Nat.pow_le_pow_left h 4).trans
    rw [mul_pow,pow_succ (2:ℕ) n]
    exact (Nat.mul_le_mul_left _ ih).trans (by
      rw [Nat.mul_comm _ (2 : ℕ),← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide))

theorem band_count (hK : 2^256 ≤ K) (he : e^8 ≤ K) :
    ∃ n : ℕ, n^2 ≤ K ∧ K^e * K^10000 ≤ 2^n := by
  have hk : 0 < K := (by decide : 0 < 2^256).trans_le hK
  have hx := Nat.log_mono_right (b := 2) hK
  rw [Nat.log_pow (by decide)] at hx
  have h₁ : (Nat.log 2 K+1)^4 ≤ K :=
    (fourth _ (by omega)).trans (Nat.pow_log_le_self 2 hk.ne')
  have h₂ : (e+10000)^4 ≤ K := by
    rcases le_total e 10000 with h|h
    · exact (Nat.pow_le_pow_left (show e+10000 ≤ 20000 by omega) 4).trans
        ((by decide : 20000^4 ≤ 2^256).trans hK)
    apply (Nat.pow_le_pow_left (show e+10000 ≤ 2*e by omega) 4).trans
    rw [mul_pow]
    have hle : 2^4 ≤ e^4 := Nat.pow_le_pow_left (by omega) _
    exact (Nat.mul_le_mul_right _ hle).trans
      ((show e^4*e^4 = e^8 from (pow_add e 4 4).symm).trans_le he)
  refine ⟨(Nat.log 2 K+1)*(e+10000),?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,show 2*2 = 4 by decide,mul_pow,sq]
    exact Nat.mul_le_mul h₁ h₂
  · rw [← pow_add,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le _

theorem band_cutoff {n : ℕ} (hn : K^e * K^10000 ≤ 2^n)
    (hK : 2^256 ≤ K) (hh : Fintype.card H ≤ K^e) :
    (Fintype.card H : ℝ) * (1 / (2:ℝ)^n) ≤ 1 / (K:ℝ)^10000 := by
  have hk : (0 : ℝ) < K := by linarith only [big hK]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (K^10000) hh).trans hn

end LogRank.PaneFlow
