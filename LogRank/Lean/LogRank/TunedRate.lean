module

public import LogRank.BlendLog
public import LogRank.FinalCounts

/-! Balance the two iteration counts against a corrected iterated logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Real
variable {J H U M x : ℝ}

def weight (J : ℝ) := 1+log (J/(1+log J))
def scale (J : ℝ) := √(J*weight J)

theorem sides (hJ : 1 ≤ J) :
    1 ≤ weight J ∧ weight J ≤ 1+log J ∧ 1+log J ≤ 2*weight J := by
  have h₁ := log_nonneg hJ
  have h₂ : 0 < J := zero_lt_one.trans_le hJ
  have h₃ : 0 < 1+log J := by positivity
  have h₄ : 1+log J ≤ J := by linarith only [log_le_sub_one_of_pos h₂]
  have h₅ : 1 ≤ J/(1+log J) := (one_le_div h₃).mpr h₄
  have h₆ := log_le_sub_one_of_pos (show 0 < (1+log J)/2 by positivity)
  rw [log_div h₃.ne' (by norm_num)] at h₆
  refine ⟨le_add_of_nonneg_right (log_nonneg h₅),?_⟩
  unfold weight
  rw [log_div h₂.ne' h₃.ne']
  have h₇ := log_nonneg (show 1 ≤ 1+log J by linarith)
  constructor <;> linarith only [h₆,Blend.small_log,h₇]

theorem identity (hJ : 1 ≤ J) :
    let x := J/scale J
    0 < x ∧ x*weight J = scale J ∧ x^2*weight J = J := by
  intro x
  have hu := (sides hJ).1
  have hp : 0 < scale J := by unfold scale;positivity
  have he : x*weight J = scale J := by
    unfold x
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne',← sq]
    exact (sq_sqrt (by positivity)).symm
  exact ⟨div_pos (by linarith) hp,he,by rw [sq,mul_assoc,he];exact div_mul_cancel₀ _ hp.ne'⟩

theorem window (hJ : 1 ≤ J) (hx : 12000 ≤ x)
    (he : x^2*weight J = J) :
    9 ≤ weight J ∧ 64*weight J ≤ x ∧ x^2/2 ≤ J/(1+log J) := by
  have h : (0:ℝ) < x := by linarith
  have h₁ := log_nonneg hJ
  have h₂ : 0 < 1+log J := by positivity
  obtain ⟨_,hl,hu⟩ := sides hJ
  have hh : x^2/2 ≤ J/(1+log J) := (le_div_iff₀ h₂).mpr (by
    linarith only [he,mul_le_mul_of_nonneg_left hu (sq_nonneg x)])
  have hw : J/(1+log J) ≤ x^2 := (div_le_iff₀ h₂).mpr (by
    linarith only [he,mul_le_mul_of_nonneg_left hl (sq_nonneg x)])
  refine ⟨?_,?_,hh⟩
  · have hj := log_le_log (show (0:ℝ)<2^16 by positivity)
      (show (2:ℝ)^16 ≤ J/(1+log J) from le_trans (by nlinarith : (2:ℝ)^16 ≤ x^2/2) hh)
    rw [log_pow,Nat.cast_ofNat] at hj
    unfold weight
    linarith only [hj,log_base_floor]
  have ht := log_le_log (show 0 < J/(1+log J) by positivity) hw
  rw [log_pow,Nat.cast_ofNat] at ht
  have hd := log_le_sub_one_of_pos (show 0 < x/(2^8) by positivity)
  rw [log_div h.ne' (by positivity),log_pow,Nat.cast_ofNat] at hd
  unfold weight
  linarith only [hx,ht,hd,Blend.small_log]

end LogRank.Tuned
