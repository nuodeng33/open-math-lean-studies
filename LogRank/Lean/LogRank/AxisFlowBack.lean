module

public import LogRank.AxisFlowInterface

/-! Explicit right factors on a rectangular frame, with the nullspace set to zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

variable [DecidableEq I] {w : I → ℝ} {R : ℝ}

def back (V : Matrix I J ℝ) (w : I → ℝ) : Matrix J I ℝ :=
  Vᵀ * axes V * diagonal (fun k => w k / (Arc.Sharp.axis V).d k)

theorem covariance (V : Matrix I J ℝ) :
    V * Vᵀ = axes V * diagonal (Arc.Sharp.axis V).d * (axes V)ᵀ := by
  refine (Arc.Sharp.axis V).eq.trans ?_
  unfold BinaryGrowth.rebuild axes
  congr 2
  ext k l
  by_cases h : k = l <;> simp [h]

theorem covariance_axes (V : Matrix I J ℝ) :
    V * Vᵀ * axes V = axes V * diagonal (Arc.Sharp.axis V).d := by
  conv_lhs => lhs; rw [covariance]
  rw [Matrix.mul_assoc _ (axes V)ᵀ,axes_right_of,Matrix.mul_one]

theorem back_factor (hm : ∀ k, w k ^ 2 ≤ R * (Arc.Sharp.axis V).d k) :
    V * back V w = axes V * diagonal w := by
  rw [back,← Matrix.mul_assoc,← Matrix.mul_assoc,covariance_axes,
    Matrix.mul_assoc,diagonal_mul_diagonal]
  congr 2
  funext k
  by_cases h : (Arc.Sharp.axis V).d k = 0
  · have hh := hm k
    rw [h,mul_zero] at hh
    simp [h,show w k = 0 from by nlinarith only [hh]]
  exact mul_div_cancel₀ _ h

theorem back_gram (V : Matrix I J ℝ) (w : I → ℝ) :
    (back V w)ᵀ * back V w =
      diagonal (fun k => w k ^ 2 / (Arc.Sharp.axis V).d k) := by
  have he : (Vᵀ * axes V)ᵀ * (Vᵀ * axes V) = diagonal (Arc.Sharp.axis V).d := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V,
      covariance_axes,← Matrix.mul_assoc,axes_right_of,Matrix.one_mul]
  rw [back,transpose_mul,diagonal_transpose,Matrix.mul_assoc,← Matrix.mul_assoc
    (Vᵀ * axes V)ᵀ,he,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases h : (Arc.Sharp.axis V).d k = 0
  · simp [h]
  field_simp

theorem back_cost (hm : ∀ k, w k ^ 2 ≤ R * (Arc.Sharp.axis V).d k) (hr : 0 ≤ R) :
    Cost (back V w) R := by
  apply Arc.Sharp.of_limit
  rw [back_gram]
  intro y
  unfold PairBand.quad
  simp only [mulVec_diagonal,dotProduct,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h : w k ^ 2 / (Arc.Sharp.axis V).d k ≤ R := by
    rcases ((Arc.Sharp.axis V).nn k).eq_or_lt with he|he
    · rw [← he,div_zero]
      exact hr
    exact (div_le_iff₀ he).mpr (hm k)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right h (mul_self_nonneg _)

theorem back_mass (hm : ∀ k, w k ^ 2 ≤ R * (Arc.Sharp.axis V).d k ^ 2) :
    Angle.mass (back V w) ≤ R * Angle.mass V := by
  rw [Angle.mass,Matrix.trace_mul_comm,back_gram,trace_diagonal,Angle.mass,
    ← (Arc.Sharp.axis V).sum_d,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rcases ((Arc.Sharp.axis V).nn k).eq_or_lt with he|he
  · rw [← he,div_zero,mul_zero]
  rw [div_le_iff₀ he,mul_assoc,← sq]
  exact hm k

end LogRank.AxisFlow
