module

public import LogRank.IrisRead
public import LogRank.IrisChain

/-! Two possibly noncommuting spectra can share a single rectangular synthesis matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {d n : ℕ} {c : ℝ} {x y : J → ℝ} {D : Matrix I J ℝ}

def axes (D : Matrix I J ℝ) (x : J → ℝ) := D * diagonal x * Dᵀ

omit [Fintype I] in
theorem axes_entry (D : Matrix I J ℝ) (x : J → ℝ) (i k : I) :
    axes D x i k = ∑ j, D i j * x j * D k j := by
  rw [axes,Matrix.mul_apply]
  simp only [mul_diagonal,Matrix.transpose_apply]

omit [Fintype I] in
theorem cov_axes (D : Matrix I J ℝ) (x : J → ℝ) :
    cov D x = axes D (fun j => (x j)^2) := by
  ext i k
  rw [cov,Matrix.mul_apply,axes_entry]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply,mul_diagonal,mul_diagonal]
  ring

omit [Fintype I] in
theorem axes_pos (D : Matrix I J ℝ) (hx : ∀ j, 0 ≤ x j) : (axes D x).PosSemidef :=
  Angle.sandwich (posSemidef_diagonal_iff.mpr hx) D

omit [Fintype I] in
theorem axes_sub (D : Matrix I J ℝ) (x y : J → ℝ) :
    axes D (x-y) = axes D x - axes D y := by
  ext i k
  simp only [axes_entry,Matrix.sub_apply,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]

omit [Fintype I] in
theorem axes_smul (D : Matrix I J ℝ) (c : ℝ) (x : J → ℝ) :
    axes D (c • x) = c • axes D x := by
  ext i k
  simp only [axes_entry,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit [Fintype I] in
theorem track_axes (D : Matrix I J ℝ) (x w : ℕ → J → ℝ) (b : ℕ → ℝ)
    (h₀ : ∀ j, x 0 j = 0) (hx : ∀ i ≤ n, ∀ j, 0 ≤ x i j)
    (hm : ∀ i < n, ∀ j, x i j ≤ x (i+1) j)
    (hw : ∀ i < n, ∀ j, x (i+1) j ≤ c*(w i j)^2)
    (hb : ∀ i < n, ∀ j, x (i+1) j - x i j ≤ b i*(c*(w i j)^2))
    (hp : ∀ i < n, 0 ≤ b i) :
    Track n c (fun i => axes D (x i)) (fun i => cov D (w i)) b := by
  refine ⟨?_,fun i hi => axes_pos D (hx i hi),?_,?_,?_,?_,hp⟩
  · ext i k
    simp [axes_entry,h₀]
  · intro i hi
    rw [← axes_sub]
    exact axes_pos D fun j => sub_nonneg.mpr (hm i hi j)
  · intro i _
    rw [cov_axes]
    exact axes_pos D fun j => sq_nonneg _
  · intro i hi
    rw [cov_axes,← axes_smul,← axes_sub]
    exact axes_pos D fun j => sub_nonneg.mpr (hw i hi j)
  intro i hi
  rw [cov_axes,← axes_smul,← axes_smul,← axes_sub,← axes_sub]
  exact axes_pos D fun j => sub_nonneg.mpr (hb i hi j)

end LogRank.Iris
