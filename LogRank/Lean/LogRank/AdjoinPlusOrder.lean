module

public import LogRank.AdjoinPlusDouglas
public import LogRank.MicaShift

/-! The soft cutoff itself bounds the second Gram, without squaring the cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {V : Matrix I J ℝ} {H : Matrix I L ℝ} {G : Matrix I I ℝ} {R : ℝ}

theorem shrink_cap (hg : Shrink V (R^2)⁻¹ G) :
    ((R • V)*(R • V)ᵀ - G).PosSemidef := by
  apply Mica.psd_of (by rw [transpose_sub,transpose_mul,transpose_transpose,hg.symmetric])
  intro x
  have h := hg.minimal x 0
  rw [Mica.optimum hg,sub_zero,show en (0 : I → ℝ) = 0 from zero_dotProduct _,
    mul_zero,add_zero] at h
  have hr := inv_pos.mp hg.pos
  rw [inv_mul_le_iff₀ hr] at h
  have he := test_cov (R • V)ᵀ x
  rw [transpose_transpose] at he
  rw [sub_mulVec,dotProduct_sub,sub_nonneg,← he,transpose_smul,test_scale]
  exact h

theorem dominated (hg : Shrink V (R^2)⁻¹ G) (hh : (G-H*Hᵀ).PosSemidef) :
    Contractive H ∧ ∃ C : Matrix J L ℝ, Contractive C ∧ H = (R • V)*C := by
  have hi : (1-H*Hᵀ).PosSemidef := by
    simpa only [sub_add_sub_cancel] using (Mica.shrink_neg hg).add hh
  have hv : ((R • V)*(R • V)ᵀ - H*Hᵀ).PosSemidef := by
    simpa only [sub_add_sub_cancel] using (shrink_cap hg).add hh
  refine ⟨?_,douglas hv⟩
  have ht : Contractive Hᵀ := by
    intro x
    have hx := (posSemidef_iff_dotProduct_mulVec.mp hi).2 x
    rw [star_trivial,sub_mulVec,dotProduct_sub,one_mulVec,sub_nonneg] at hx
    rwa [test_cov,transpose_transpose]
  simpa only [transpose_transpose] using ht.trans

theorem product_short (hv : Contractive V) {A : Matrix J L ℝ} (ha : Contractive A) :
    Contractive (V*A) := by
  intro x
  rw [test,← mulVec_mulVec]
  exact (hv _).trans (ha x)

end LogRank.AdjoinPlus
