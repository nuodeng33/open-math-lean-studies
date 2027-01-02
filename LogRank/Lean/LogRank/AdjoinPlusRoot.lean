module

public import LogRank.AdjoinPlusClock

/-! The matrix clock H = D (1 - H) exists for any positive D, including singular roots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {V : Matrix I J ℝ}
    {H G D : Matrix I I ℝ} {R : ℝ}

theorem clock_exists (hd : D.PosSemidef) :
    ∃ H : Matrix I I ℝ, H = D*(1-H) := by
  obtain ⟨A,ha,hs⟩ := Angle.root_exists hd
  obtain ⟨Y,hy⟩ := shrink_exists A (show (0:ℝ) < 1 by norm_num)
  refine ⟨Y,?_⟩
  have he : D = A*Aᵀ := by rw [Angle.sym ha,hs]
  apply Matrix.mulVec_injective
  funext v
  rw [he,← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,hy.normal,one_smul]

theorem root_cap (hg : Shrink V (R^2)⁻¹ G) (hR : 0 ≤ R)
    (hd : D.PosSemidef) (hs : D*D = V*Vᵀ) (he : H = (R • D)*(1-H)) :
    (G-H*Hᵀ).PosSemidef := by
  apply clock_cap hg (hd.smul hR) he
  rw [transpose_smul,transpose_smul,Angle.sym hd,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,hs,sub_self]
  exact PosSemidef.zero

theorem root_clock (hg : Shrink V (R^2)⁻¹ G) (hR : 0 ≤ R) :
    ∃ D H : Matrix I I ℝ, D.PosSemidef ∧ D*D = V*Vᵀ ∧
      H = (R • D)*(1-H) ∧ (G-H*Hᵀ).PosSemidef := by
  have hv : (V*Vᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose V
  obtain ⟨S,hs,he⟩ := Angle.root_exists hv
  obtain ⟨Y,hy⟩ := clock_exists (hs.smul hR)
  exact ⟨S,Y,hs,he,hy,root_cap hg hR hs he hy⟩

end LogRank.AdjoinPlus
