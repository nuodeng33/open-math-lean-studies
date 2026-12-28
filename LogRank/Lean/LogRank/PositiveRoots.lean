module

public import LogRank.XorSampler
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! Real symmetric decompositions including singular matrices.
We use the spectral theorem only in the finite real case. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

omit [Fintype I] in
theorem sym (h : A.PosSemidef) : Aᵀ = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

omit [Fintype J] in
theorem sandwich (h : A.PosSemidef) (X : Matrix J I ℝ) :
    (X * A * Xᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same X

theorem psd_square (h : Aᵀ = A) : (A*A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,h] using
    posSemidef_self_mul_conjTranspose A

omit [Fintype J] in
theorem vanish (h : Mᵀ * M = 0) : M = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rwa [conjTranspose_eq_transpose_of_trivial]

open BinaryGrowth
variable [DecidableEq I]

theorem decompose (h : A.PosSemidef) :
    ∃ (O : Matrix I I ℝ) (d : I → ℝ), O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧
      (∀ i, 0 ≤ d i) ∧ A = rebuild O d := by
  let h' := h.isHermitian
  refine ⟨h'.eigenvectorUnitary,h'.eigenvalues,?_,?_,h.eigenvalues_nonneg,rebuilt h'⟩
  · rw [← conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self _
  rw [← conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self _

theorem build_pos (O : Matrix I I ℝ) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (rebuild O d).PosSemidef := sandwich (posSemidef_diagonal_iff.mpr hd) O

theorem build_prod (h : Uᵀ * U = 1) (d e : I → ℝ) :
    rebuild U d * rebuild U e = rebuild U (fun i => d i * e i) := by
  simp only [rebuild,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ,h,Matrix.one_mul,← Matrix.mul_assoc (diagonal d),
    diagonal_mul_diagonal]

theorem root_exists (h : A.PosSemidef) : ∃ R : Matrix I I ℝ, R.PosSemidef ∧ R * R = A := by
  obtain ⟨O,d,_,ho,hd,he⟩ := decompose h
  refine ⟨rebuild O (fun i => Real.sqrt (d i)),build_pos O (fun i => Real.sqrt_nonneg _),?_⟩
  simp only [build_prod ho,Real.mul_self_sqrt (hd _),he]

theorem inverse_range (h : A.PosSemidef) :
    ∃ R : Matrix I I ℝ, Rᵀ = R ∧ A * R * A = A ∧ A*R = R*A := by
  obtain ⟨O,d,_,ho,_,he⟩ := decompose h
  refine ⟨rebuild O (fun i => (d i)⁻¹),?_,?_,?_⟩
  · simp only [rebuild,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  · rw [he,build_prod ho,build_prod ho]
    congr 1
    funext i
    by_cases ht : d i = 0
    · simp [ht]
    rw [mul_inv_cancel₀ ht,one_mul]
  rw [he,build_prod ho,build_prod ho]
  simp only [mul_comm]

end LogRank.Angle
