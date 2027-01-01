module

public import LogRank.PaneFlowBase
public import LogRank.SampleCovariance
public import LogRank.CrossProbe
public import LogRank.ShrinkCovariance

/-! Spectral coordinates and two-sided tests on an empirical band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {T : Finset Y} {v : Y → H → ℝ}
open Compression
namespace Band
variable [DecidableEq H] (A : Spectrum v T) (S : Finset H)

def incl : Matrix H (↥S) ℝ := Matrix.of fun i j => A.frame i j.val

theorem incl_col (j : ↥S) : (incl A S).col j = A.frame.col j.val := rfl

theorem gram : (incl A S)ᵀ * incl A S = 1 := by
  ext i j
  change (A.frameᵀ * A.frame) i.val j.val = _
  rw [A.left,Matrix.one_apply,Matrix.one_apply]
  simp

theorem short : Contractive (incl A S) := by
  intro x
  rw [test_cov,gram,one_mulVec]

theorem col_unit (j : ↥S) : (incl A S).col j ⬝ᵥ (incl A S).col j = 1 := by
  change ((incl A S)ᵀ * incl A S) j j = _
  rw [gram,one_apply_eq]

theorem incl_test (D : Matrix Z H ℝ) :
    Angle.mass (D * incl A S) = ∑ i ∈ S, test D (A.frame.col i) := by
  rw [mass_after]
  exact sum_attach S (fun i => test D (A.frame.col i))

theorem read (x : H → ℝ) (i : ↥S) :
    ((incl A S)ᵀ *ᵥ x) i = A.frame.col i.val ⬝ᵥ x := rfl

theorem read_avg :
    avg T (fun i => test (incl A S)ᵀ (v i)) = ∑ j ∈ S, A.val j := by
  have he (i : Y) :
      test (incl A S)ᵀ (v i) = ∑ j : ↥S, (A.frame.col j.val ⬝ᵥ v i)^2 := by
    simp only [test,dotProduct,read,sq]
  simp only [he,avg_sum,A.coordinate]
  exact sum_attach S A.val

theorem measure (D : Matrix Z H ℝ) :
    avg T (fun i => test D (v i)) = ∑ j, A.val j * test D (A.frame.col j) := by
  have he (x : H → ℝ) : test D x = ∑ z, (D z ⬝ᵥ x)^2 := by
    simp only [test,mulVec,dotProduct,sq]
  simp only [he,avg_sum,A.ray,Finset.mul_sum]
  rw [sum_comm]

theorem measure_lower (D : Matrix Z H ℝ) {p : ℝ} (hl : ∀ i ∈ S, p ≤ A.val i) :
    p * Angle.mass (D * incl A S) ≤ avg T (fun i => test D (v i)) := by
  rw [incl_test,Finset.mul_sum,measure A]
  apply le_trans (b := ∑ j ∈ S, A.val j * test D (A.frame.col j))
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hl i hi) (test_nonneg _ _)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun j _ _ => mul_nonneg (A.nonneg j) (test_nonneg _ _)

theorem read_col (i : H) :
    (incl A S)ᵀ *ᵥ A.frame.col i = fun j : ↥S => if j.val = i then 1 else 0 := by
  funext j
  change (A.frameᵀ * A.frame) j.val i = _
  rw [A.left,Matrix.one_apply]

theorem measure_upper (D : Matrix Z (↥S) ℝ) {p : ℝ} (hu : ∀ i ∈ S, A.val i ≤ p) :
    avg T (fun i => test (D * (incl A S)ᵀ) (v i)) ≤ p * Angle.mass D := by
  have he (j : ↥S) : (incl A S)ᵀ *ᵥ A.frame.col j.val = Pi.single j 1 := by
    rw [read_col]
    funext l
    simp [Pi.single_apply]
  rw [measure A,← sum_subset (subset_univ S)]
  · rw [← sum_attach S,attach_eq_univ,mass_cols,Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [test,← mulVec_mulVec,he,mulVec_single_one]
    exact mul_le_mul_of_nonneg_right (hu j j.property) (Angle.nn _)
  intro i _ hi
  have hzero : (incl A S)ᵀ *ᵥ A.frame.col i = 0 := by
    rw [read_col]
    funext j
    simp [show j.val ≠ i from fun h => hi (h ▸ j.property)]
  rw [test,← mulVec_mulVec,hzero,mulVec_zero,dotProduct_zero,mul_zero]

end Band

end LogRank.PaneFlow
