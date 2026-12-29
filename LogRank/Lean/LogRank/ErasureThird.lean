module

public import LogRank.ErasurePressure

/-! On a cube with more than 128d points a VC-d predictor gets strictly less than two thirds of all unweighted bits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open Real

theorem ratio_log : 17*log (3/2) ≤ 10*log 2 := by
  have hu := Real.log_le_log (show (0:ℝ)<(3/2)^17 by positivity)
    (show (3/2:ℝ)^17 ≤ 2^10 by norm_num)
  rw [Real.log_pow,Real.log_pow] at hu
  push_cast at hu
  exact hu

theorem fraction_log : log (1+1/128) ≤ log 2/64 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at h
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1/128)
  linarith only [h,he]

theorem two_thirds [Fintype Y] {g : X → Y → Bool} (hg : Small g 0 d)
    (l : Fin n ↪ X) (y : (Fin n → Bool) ↪ Y) (hn : 128*d < n) :
    gain g l y < (2:ℝ)^n*n*(2/3) := by
  by_contra! hs
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hh := score_bound hg l y hs (by norm_num : (0:ℝ)<1/128) (by norm_num) hp.le
  have he : (1/128:ℝ) = ((2:ℝ)^7)⁻¹ := by norm_num
  rw [exp_log (by norm_num : (0:ℝ)<2),show (1+2:ℝ) = 3 by norm_num] at hh
  have hf : -log (1/128) = 7*log 2 := by
    rw [he,log_inv,neg_neg,log_pow]
    norm_num
  rw [hf] at hh
  have hv : 128*(d:ℝ) < n := by exact_mod_cast hn
  have hr := mul_le_mul_of_nonneg_left ratio_log (Nat.cast_nonneg (α := ℝ) n)
  have ht := mul_le_mul_of_nonneg_left fraction_log (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hh,hr,ht,mul_lt_mul_of_pos_right hv hp,mul_nonneg
    (Nat.cast_nonneg (α := ℝ) n) hp.le]

end LogRank.Erasure
