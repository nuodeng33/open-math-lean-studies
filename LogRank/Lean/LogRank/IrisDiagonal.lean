module

public import LogRank.IrisPhysical
public import LogRank.IrisAxes

/-! Pointwise tail conditions on the two masks imply the operator comparison for the marked bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}
variable {n : ℕ} {x : Axis Z d → ℝ} {c δ : ℝ}

theorem axes_add {I J : Type} [Fintype J] [DecidableEq J]
    (D : Matrix I J ℝ) (x y : J → ℝ) :
    axes D (x+y) = axes D x + axes D y := by
  ext i k
  simp only [axes_entry,Matrix.add_apply,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem axes_both (U V : Op Z d) (x y : Coef Z d) :
    axes (fromCols U V) (Sum.elim x y) = axes U x + axes V y := by
  ext i k
  simp [axes_entry,Fintype.sum_sum_type]

theorem axes_both_one (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) :
    axes (fromCols U V) 1 = (2:ℝ) • (1 : Op Z d) := by
  rw [show (1 : Axis Z d → ℝ) = Sum.elim (1 : Coef Z d) (1 : Coef Z d)
    by funext i; cases i <;> rfl,axes_both]
  have h (A : Op Z d) : axes A 1 = A * Aᵀ := by
    ext i j
    simp [axes_entry,Matrix.mul_apply]
  rw [h,h,hu,hv,two_smul]

theorem axisCov_le (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (he : ∀ j, (w j)^2 ≤ c*x j + δ/2) :
    (c • axes (fromCols U V) x + δ • (1 : Op Z d) - axisCov U V w).PosSemidef := by
  have h : δ • (1 : Op Z d) = axes (fromCols U V) ((δ/2) • 1) := by
    rw [axes_smul,axes_both_one hu hv,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [axisCov,cov_axes,h,← axes_smul,← axes_add,← axes_sub]
  apply axes_pos
  intro j
  simpa only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
    mul_one,sub_nonneg] using he j

end LogRank.Iris
