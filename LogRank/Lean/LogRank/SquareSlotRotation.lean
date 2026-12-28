module

public import LogRank.SquareSlotWeighted

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {U H P : Matrix I I ℝ} {u : I → ℝ}

theorem columns_unit [DecidableEq I] (hu : Uᵀ*U = 1) (i : I) :
    en (U.col i) = 1 := by
  change (Uᵀ*U) i i = 1
  rw [hu,Matrix.one_apply_eq]

theorem columns_shorten [DecidableEq J] (M : Matrix I J ℝ) (h : Mᵀ*M = 1) :
    Moment.Contractive M := by
  intro x
  rw [Moment.test_cov,h,one_mulVec]

omit [Fintype J] in
theorem frame_columns [DecidableEq I] [DecidableEq J] (hu : Uᵀ*U = 1) (e : J ↪ I) :
    (U.submatrix id e)ᵀ * U.submatrix id e = 1 := by
  ext i j
  change (Uᵀ*U) (e i) (e j) = _
  simp only [hu,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq]

theorem multiplication_column [DecidableEq I] (hu : Uᵀ*U = 1)
    (hd : H*Hᵀ = U*diagonal u*Uᵀ) (i : I) :
    (H*Hᵀ) *ᵥ U.col i = u i • U.col i := by
  funext j
  change ((H*Hᵀ)*U) j i = _
  rw [hd,Matrix.mul_assoc (U*diagonal u),hu,Matrix.mul_one,mul_diagonal]
  exact mul_comm _ _

theorem fixed_column [DecidableEq I] (hu : Uᵀ*U = 1)
    (hd : H*Hᵀ = U*diagonal u*Uᵀ) (hp : P*H = H) {i : I} (hi : i ∈ active u) :
    P *ᵥ U.col i = U.col i := by
  suffices u i • (P *ᵥ U.col i) = u i • U.col i from
    smul_right_injective _ ((active_iff _ _).mp hi).ne' this
  rw [← mulVec_smul,← multiplication_column hu hd,mulVec_mulVec,
    ← Matrix.mul_assoc,hp]

theorem column_weight [DecidableEq I] (hu : Uᵀ*U = 1)
    (hd : H*Hᵀ = U*diagonal u*Uᵀ) (i : I) :
    en (Hᵀ *ᵥ U.col i) = u i := by
  rw [en,← adjoint H,mulVec_mulVec,multiplication_column hu hd,dotProduct_smul,
    ← en,columns_unit hu,smul_eq_mul,mul_one]

theorem rotate [DecidableEq I] (hc : Moment.Contractive H) (hp : P*H = H) :
    ∃ (U : Matrix I I ℝ) (u : I → ℝ), Uᵀ*U = 1 ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ 1) ∧
      H*Hᵀ = U*diagonal u*Uᵀ ∧ (∑ i, u i) = Angle.mass H ∧
      ∀ i ∈ active u, P *ᵥ U.col i = U.col i := by
  have hpsd : (H*Hᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose H
  obtain ⟨O,v,h₁,h₂,hv,he⟩ := Angle.decompose hpsd
  refine ⟨O,v,h₂,hv,?_,he,?_,fun _ hi => fixed_column h₂ he hp hi⟩
  · intro i
    rw [← column_weight h₂ he]
    exact (hc.trans (O.col i)).trans_eq (columns_unit h₂ _)
  calc
    _ = Angle.mass (Hᵀ*O) := by
      rw [mass_cols]
      exact sum_congr rfl fun i _ => (column_weight h₂ he i).symm
    _ = Angle.mass Hᵀ := by
      rw [Angle.mass,Angle.mass,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Hᵀ O,h₁,
        Matrix.mul_one]
    _ = _ := Angle.mass_trans H

end LogRank.Square
