module

public import LogRank.BrookRatesCut

/-! Simultaneous reversal costs with the time-dependent output and input scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression Sobolev
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {T : ℝ}

theorem W_preimage_of_le (u : Coef Z d) (N : ℕ) (t : ℝ)
    (hT : (16:ℝ)^N ≤ exp T) :
    ∃ C : Op Z d, diagonal (fun i => if band u N i ≤ N then
      W T (band u N i) t / √(b (band u N i) t) else 0) =
      (Q u)ᵀ * kernel u * C ∧ Cost C ((2 * exp t)^2) := by
  apply band_preimage u N
  · intro i hi
    exact ite_eq_right (not_le.mpr hi)
  intro i hi
  have hp := b_pos (band u N i) t
  have hw := W_pos T (band u N i) t
  rw [ite_eq_left hi,abs_of_pos (by positivity : 0 < W T (band u N i) t / √(b (band u N i) t))]
  exact W_target t ((pow_le_pow_right₀ (by norm_num) hi).trans hT)

theorem W_preimage (u : Coef Z d) (N : ℕ) (t : ℝ) :
    ∃ C : Op Z d, diagonal (fun i => if band u N i ≤ N then
      W (bandTime (N+1)) (band u N i) t / √(b (band u N i) t) else 0) =
      (Q u)ᵀ * kernel u * C ∧ Cost C ((2 * exp t)^2) :=
  W_preimage_of_le u N t (band_le_exp (Nat.le_succ N))

theorem b_residual (u : Coef Z d) (N : ℕ) (t : ℝ) :
    Cost (diagonal (fun i => if band u N i = 0 then (0:ℝ) else √(b (band u N i) t)) *
      ((Q u)ᵀ * kernel u)) ((32 / exp t)^2) := by
  apply band_residual u N
  · intro i hi
    exact ite_eq_left hi
  intro i hi
  rw [ite_eq_right hi.ne',abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb := (div_le_iff₀ (by positivity : 0 < (16:ℝ)^(band u N i))).mp
    (b_source (band u N i) t)
  apply hb.trans_eq
  rw [show (16:ℝ)^band u N i = 16^(band u N i - 1) * 16 by
    rw [← pow_succ,Nat.sub_add_cancel hi]]
  ring

end LogRank.Square.Fast.Brook
