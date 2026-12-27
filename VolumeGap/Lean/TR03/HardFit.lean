module

public import TR03.HardRidge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A small Frobenius error on the head forces a uniform frame bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem aat (X : Matrix ι κ ℝ) : (X * Xᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X

theorem trace_cap {A : Sq ι} (h : A.PosSemidef) {c : ℝ} (hc : A.trace ≤ c) :
    (c • 1 - A).PosSemidef := by
  obtain ⟨V,hv⟩ := real_diag h.isHermitian
  have hd : (diagonal fun i => c - h.isHermitian.eigenvalues i).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    refine le_trans (single_le_sum (fun j _ => h.eigenvalues_nonneg j) (mem_univ i)) ?_
    rwa [← gram_trace _ V,hv]
  have hh := psd_pull hd V.val
  have he : diagonal (fun i => c - h.isHermitian.eigenvalues i) =
      c • (1 : Sq ι) - diagonal h.isHermitian.eigenvalues := by
    ext i j
    by_cases h₀ : i = j <;> simp [h₀]
  rwa [he,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,orth,
    ← gram,hv] at hh

theorem fit_cap (C : Sq ι) (he : ((1-C)ᵀ * (1-C)).trace ≤ 1 / 4) :
    (C * Cᵀ - (1/4:ℝ) • 1).PosSemidef := by
  rw [Matrix.trace_mul_comm] at he
  have h := trace_cap (aat (1-C)) he
  let X := C - (1/2:ℝ) • 1
  have h' := (aat X).smul (by norm_num : (0:ℝ) ≤ 2)
  have he' : (1/4:ℝ) • (1 : Sq ι) - (1-C)*(1-C)ᵀ + (2:ℝ) • (X * Xᵀ) =
      C*Cᵀ - (1/4:ℝ) • 1 := by
    ext i j
    simp only [X,transpose_sub,transpose_one,transpose_smul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [← he']
  exact h.add h'

omit [DecidableEq κ] in
theorem full_head {Y : Matrix ι κ ℝ} {B : Matrix κ ι ℝ}
    (he : ((1-Y*B)ᵀ * (1-Y*B)).trace ≤ 1 / 4) : (Y * Yᵀ).PosDef := by
  have h := (PosDef.one.smul (show (0:ℝ) < 1/4 by norm_num)).add_posSemidef
    (fit_cap _ he)
  rw [add_sub_cancel] at h
  have hi : Function.Injective Yᵀ.mulVec := by
    intro x y heq
    apply h.mulVec_injective
    simp only [← mulVec_mulVec,transpose_mul,heq]
  simpa only [conjTranspose_eq_transpose_of_trivial,transpose_transpose] using
    PosDef.conjTranspose_mul_self _ hi

end TR03.Hard
