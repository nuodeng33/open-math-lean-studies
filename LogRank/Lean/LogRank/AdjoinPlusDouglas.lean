module

public import LogRank.Adjoin

/-! A finite right contraction from rectangular Gram domination, valid for singular covariance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : Matrix I J ℝ} {B : Matrix I L ℝ} {D : Matrix I I ℝ}

private theorem on_range (h : ∀ v, test Aᵀ v ≤ test Bᵀ v)
    (hd : B*Bᵀ*D*(B*Bᵀ) = B*Bᵀ) : Aᵀ * (D*(B*Bᵀ)) = Aᵀ := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,eq_comm,← sub_eq_zero,← Matrix.mulVec_sub]
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ((h _).trans ?_) (test_nonneg _ _)
  rw [test_cov,transpose_transpose,Matrix.mulVec_sub,mulVec_mulVec,
    ← Matrix.mul_assoc (B*Bᵀ) D,hd,sub_self,dotProduct_zero]

theorem factor_of_test (h : ∀ v, test Aᵀ v ≤ test Bᵀ v) :
    ∃ C : Matrix L J ℝ, Contractive C ∧ A = B*C := by
  have hg : (B*Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose B
  obtain ⟨D,hs,hd,_⟩ := Angle.inverse_range hg
  let X := Aᵀ * (D*B)
  let P := Bᵀ * (D*B)
  have hf : X * Bᵀ = Aᵀ := by
    unfold X
    rw [Matrix.mul_assoc,Matrix.mul_assoc, on_range h hd]
  have hp : P * Bᵀ = Bᵀ := by
    unfold P
    rw [Matrix.mul_assoc,Matrix.mul_assoc,on_range (A := B) (fun _ => le_rfl) hd]
  have hps : Pᵀ = P := by
    unfold P
    rw [transpose_mul,transpose_mul,hs,transpose_transpose,Matrix.mul_assoc]
  have hpi : P * P = P := by
    change P * (Bᵀ * (D*B)) = P
    rw [← Matrix.mul_assoc,hp]
  have hc : Contractive X := by
    intro v
    have hh := h ((D*B) *ᵥ v)
    rw [test,test,mulVec_mulVec,mulVec_mulVec] at hh
    exact hh.trans (proj_contractive hps hpi v)
  refine ⟨Xᵀ,hc.trans,?_⟩
  simpa only [transpose_mul,transpose_transpose] using
    (congrArg Matrix.transpose hf).symm

theorem douglas (h : (B*Bᵀ - A*Aᵀ).PosSemidef) :
    ∃ C : Matrix L J ℝ, Contractive C ∧ A = B*C := by
  apply factor_of_test
  intro v
  have hv := (posSemidef_iff_dotProduct_mulVec.mp h).2 v
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg] at hv
  rwa [test_cov,test_cov,transpose_transpose,transpose_transpose]

end LogRank.AdjoinPlus
