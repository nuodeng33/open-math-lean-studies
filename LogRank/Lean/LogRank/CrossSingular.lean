module

public import LogRank.CrossNorm

/-! A top right unit vector can be chosen without any compactness argument. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


open BinaryGrowth Angle
variable {M : Matrix H L ℝ}

theorem spectral_ceiling [DecidableEq L] (O : Matrix L L ℝ) (p : L → ℝ)
    (hO : O * Oᵀ = 1) (h : Mᵀ * M = rebuild O p)
    {i : L} (hp : ∀ j, p j ≤ p i) (v : L → ℝ) :
    test M v ≤ p i * (v ⬝ᵥ v) := by
  have hs := build_pos O (d := fun j => p i - p j) (fun j => sub_nonneg.mpr (hp j))
  have he : rebuild O (fun j => p i - p j) = p i • (1 : Matrix L L ℝ) - Mᵀ * M := by
    have hd : diagonal (fun j => p i - p j) =
        p i • (1 : Matrix L L ℝ) - diagonal p := by
      ext j k
      by_cases hj : j = k <;> simp [hj]
    rw [h,rebuild,rebuild,hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,hO]
  rw [he] at hs
  have hv := form_pos hs v
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,← test_cov] at hv
  exact sub_nonneg.mp hv

theorem top_direction (h : ¬ opLE M t) :
    ∃ (s : ℝ) (w : L → ℝ), t < s ∧ w ⬝ᵥ w = 1 ∧
      (Mᵀ * M) *ᵥ w = s^2 • w ∧ opLE M s := by
  classical
  have := threshold_fail h
  have hm : (Mᵀ*M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  obtain ⟨O,p,h₁,h₂,hp,he⟩ := decompose hm
  obtain ⟨i,_,hi⟩ := exists_max_image univ p univ_nonempty
  have hv := spectral_ceiling O p h₁ he (i := i) (fun j => hi j (mem_univ _))
  have hs : t < √(p i) := by
    by_contra! hn
    apply h
    intro v
    have hh : p i ≤ t^2 := (sqrt_le_iff.mp hn).2
    exact (hv v).trans (mul_le_mul_of_nonneg_right hh (nn _))
  refine ⟨√(p i),O.col i,hs,?_,?_,?_⟩
  · change (Oᵀ * O) i i = 1
    rw [h₂,one_apply_eq]
  · rw [sq_sqrt (hp i),he,rebuild,← mulVec_mulVec,
      show Oᵀ *ᵥ O.col i = Pi.single i 1 by
        rw [← mulVec_single_one O i,mulVec_mulVec,h₂,one_mulVec],
      mulVec_single_one]
    ext j
    rw [col_apply,mul_diagonal,Pi.smul_apply,smul_eq_mul,col_apply,mul_comm]
  intro v
  rw [sq_sqrt (hp i)]
  exact hv v

end LogRank.Moment
