module

public import LogRank.AdjoinPlusOrder

/-! Square-root clock comparison by testing against the regularized optimum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {V : Matrix I J ℝ}
    {H G D : Matrix I I ℝ} {R : ℝ}

theorem clock_variation (hd : D.PosSemidef) (he : H = D*(1-H)) (v y : I → ℝ) :
    en (Hᵀ *ᵥ v) ≤ en (Dᵀ *ᵥ (v-y)) + en y := by
  let x := Hᵀ *ᵥ v
  let p := H *ᵥ x
  let q := x-p
  have hp : D *ᵥ q = p := by
    have h := congrArg (fun M => M *ᵥ x) he.symm
    change (D*(1-H)) *ᵥ x = p at h
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec] at h
    exact h
  have hqp := Mica.dot_nonneg hd q
  rw [hp] at hqp
  have hs : en q + en p ≤ en x := by
    unfold q at hqp ⊢
    rw [sub_dotProduct] at hqp
    rw [en_sub]
    unfold en
    linarith only [hqp]
  have hc : (Dᵀ *ᵥ (v-y)) ⬝ᵥ q + y ⬝ᵥ p = en x := by
    rw [← adjoint,hp,sub_dotProduct,sub_add_cancel]
    exact adjoint H v x
  have h₁ := en_nn (Dᵀ *ᵥ (v-y)-q)
  have h₂ := en_nn (y-p)
  rw [en_sub] at h₁ h₂
  change en x ≤ _
  linarith only [h₁,h₂,hs,hc]

theorem clock_cap (hg : Shrink V (R^2)⁻¹ G) (hd : D.PosSemidef)
    (he : H = D*(1-H)) (hc : ((R • V)*(R • V)ᵀ - D*Dᵀ).PosSemidef) :
    (G-H*Hᵀ).PosSemidef := by
  apply Mica.psd_of (by rw [transpose_sub,transpose_mul,transpose_transpose,hg.symmetric])
  intro v
  have hl : en (Dᵀ *ᵥ (v-G *ᵥ v)) ≤ R^2 * en (Vᵀ *ᵥ (v-G *ᵥ v)) := by
    change test Dᵀ (v-G *ᵥ v) ≤ R^2 * test Vᵀ (v-G *ᵥ v)
    rw [← test_scale,← transpose_smul,test_cov,test_cov,transpose_transpose,transpose_transpose]
    exact Mica.dot_mono hc _
  have hx := Mica.optimum hg v
  have hr : R^2 ≠ 0 := (inv_pos.mp hg.pos).ne'
  have hy := congrArg ((R^2) * ·) hx
  simp only [mul_add,← mul_assoc,mul_inv_cancel₀ hr,one_mul] at hy
  have hh := test_cov Hᵀ v
  rw [transpose_transpose] at hh
  rw [sub_mulVec,dotProduct_sub,sub_nonneg,← hh]
  exact (clock_variation hd he v (G *ᵥ v)).trans ((add_le_add_left hl _).trans_eq hy)

end LogRank.AdjoinPlus
