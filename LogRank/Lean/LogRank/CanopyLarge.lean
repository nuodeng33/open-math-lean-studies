module

public import LogRank.CanopyLength

/-! The real threshold is uniform in the two input types. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

open PaneScale

def factorCost (d : ℕ) := threshold d + √(5000 / coeff d) + 1

theorem factorCost_lower (hd : 1000000 ≤ d) :
    1 ≤ factorCost d ∧ threshold d ≤ factorCost d ∧
      5000 ≤ coeff d * factorCost d ^ 2 := by
  have ht := threshold_one hd
  have hc := coeff_pos hd
  have hn := sqrt_nonneg (5000 / coeff d)
  unfold factorCost
  refine ⟨by linarith,by linarith,?_⟩
  have h : 5000 / coeff d ≤ (threshold d + √(5000 / coeff d) + 1)^2 :=
    (Real.sq_sqrt (by positivity : 0 ≤ 5000 / coeff d)).symm.trans_le
      (pow_le_pow_left₀ hn (by linarith) _)
  exact (div_le_iff₀' hc).mp h

theorem large_log (hd : 1000000 ≤ d)
    (hr : exp (103 * factorCost d * √(log ((r:ℝ)+1))) < (r:ℝ)+1) :
    let N := exp (factorCost d * √(log ((r:ℝ)+1)))
    1 ≤ (r:ℝ) ∧ threshold d ≤ N ∧ N ≤ (r:ℝ)+1 ∧
      √(log ((r:ℝ)+1)) ≤ log N ∧
      5000 * log ((r:ℝ)+1) ≤ coeff d * (log N)^2 := by
  have hj : 0 ≤ log ((r:ℝ)+1) := log_nonneg (by simp)
  obtain ⟨hc,he,hs⟩ := factorCost_lower hd
  have hu := Real.sqrt_nonneg (log ((r:ℝ)+1))
  have h₀ := (Real.lt_log_iff_exp_lt (by positivity)).mpr hr
  have hp := le_mul_of_one_le_left hu hc
  have hone : 1 ≤ √(log ((r:ℝ)+1)) := by
    nlinarith only [hu,h₀,hp,Real.sq_sqrt hj]
  dsimp only
  rw [Real.log_exp]
  refine ⟨?_,?_,?_,hp,?_⟩
  · have h' := Real.log_le_sub_one_of_pos (by positivity : 0 < (r:ℝ)+1)
    nlinarith only [h',hone,Real.sq_sqrt hj]
  · have h' := Real.add_one_le_exp (factorCost d * √(log ((r:ℝ)+1)))
    exact he.trans ((le_mul_of_one_le_right (zero_le_one.trans hc) hone).trans
      ((le_add_of_nonneg_right zero_le_one).trans h'))
  · exact (exp_le_exp.mpr (by linarith only [hu,hp])).trans hr.le
  · rw [mul_pow,Real.sq_sqrt hj,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs hj

end LogRank.Canopy
