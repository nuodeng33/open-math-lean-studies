module

public import LogRank.LumenTail

/-! The adjustable pairwise estimate upgrades an ordinary witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lumen

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t q : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}

theorem ordinary_tail (hR : MatchScale.Room d 0 t) (hq : 1 ≤ q)
    {v : V → H → ℝ} {w : V → L → ℝ}
    (hf : (∑ i, ∑ j, if ¬ Split Q d t q (v i) (w j) then (1:ℝ) else 0) ≤
      2 * exp (-(t:ℝ)^(2*d+2*q+3)) * (V.card:ℝ)^2) :
    (∑ i, ∑ j, if ¬ Frost.Split Q d t (v i) (w j) then (1:ℝ) else 0) ≤
      2 * exp (-(t:ℝ)^(2*d+3)) * (V.card:ℝ)^2 := by
  have ht : 1 ≤ (t:ℝ) := by linarith only [hR.real]
  apply le_trans _ (le_trans hf _)
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · rename_i hbad
      have hn : ¬ Split Q d t q (v i) (w j) := by
        rintro ⟨x,y,hv,hx,hy,hz⟩
        exact hbad ⟨x,y,hv,hx,hy.trans (one_div_le_one_div_of_le
          (lt_of_lt_of_le zero_lt_one (one_le_pow₀ ht))
          (pow_le_pow_right₀ ht (by omega))),hz⟩
      rw [ite_eq_left hn]
    split <;> norm_num
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ ht (by omega))))
      (by norm_num)) (sq_nonneg _)

end LogRank.Lumen
