module

public import LogRank.BlendTune

/-! The physical threshold costs at most a constant multiple of the square root of G times its iterated logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


open Real
variable {M F : ℝ}

theorem small_log : log 2 ≤ 1 :=
  (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)

theorem steps_log (hm : 1 ≤ M) (hf : 1 ≤ F) :
    log (2*(steps M F:ℝ)+2) ≤ 3*logWeight F := by
  have h := upper (zero_lt_one.trans_le hm) (zero_le_one.trans hf)
  have hs := div_le_self (zero_le_one.trans hf) hm
  have hh : 2*(steps M F:ℝ)+2 ≤ 2^3 * F := by linarith
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by norm_num) (ne_of_gt (zero_lt_one.trans_le hf)),log_pow] at ht
  unfold logWeight
  norm_num at ht
  linarith only [ht,small_log,log_nonneg hf]

theorem steps_charge (hm : 1 ≤ M) (hf : 1 ≤ F) (hs : F*logWeight F ≤ M^2) :
    (steps M F:ℝ)*log (2*(steps M F:ℝ)+2) ≤ 6*M := by
  obtain ⟨hl,hu⟩ := unit_bounds hf
  have hp : 0 < M := zero_lt_one.trans_le hm
  have h₁ : logWeight F ≤ M := by
    nlinarith only [hs,mul_le_mul_of_nonneg_right hu (zero_le_one.trans hl),hm,hl]
  have h₂ : F/M*logWeight F ≤ M := by rw [div_mul_eq_mul_div,div_le_iff₀ hp,← sq];exact hs
  have h₃ := mul_le_mul_of_nonneg_right (upper hp (zero_le_one.trans hf)) (zero_le_one.trans hl)
  apply (mul_le_mul_of_nonneg_left (steps_log hm hf) (Nat.cast_nonneg _)).trans
  linarith only [h₁,h₂,h₃]

theorem threshold_bill (hm : 1 ≤ M) (hf : 1 ≤ F) (hs : F*logWeight F ≤ M^2) :
    log ((threshold (steps M F):ℝ)^steps M F) ≤ 393216*M := by
  have hh := steps_charge hm hf hs
  rw [threshold,Real.log_pow,Nat.cast_pow,Real.log_pow]
  push_cast
  linarith only [hh]

end LogRank.Blend
