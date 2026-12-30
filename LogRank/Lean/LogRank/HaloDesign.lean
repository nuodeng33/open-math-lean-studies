module

public import LogRank.HaloDesignBase

/-! An isotropic coordinate matrix for an arbitrary subspace of real
functions. All rows obey the dimension bound, including rows of zero weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix RankDesign Module

variable {X : Type} [Fintype X] [Nonempty X]

private theorem whiten {I : Type} [Fintype I] [DecidableEq I] {C : Matrix I I ℝ}
    (hc : C.PosSemidef) (hd : 0 < C.det) :
    ∃ A R : Matrix I I ℝ, A * R = 1 ∧ Aᵀ * C * A = 1 ∧ A * Aᵀ = C⁻¹ := by
  obtain ⟨R,hr,he⟩ := Angle.root_exists hc
  have hn : IsUnit R.det := by
    rw [← he,det_mul] at hd
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd.ne')
  let A := R⁻¹
  have h₁ : A * R = 1 := Matrix.nonsing_inv_mul _ hn
  have h₂ : R * A = 1 := Matrix.mul_nonsing_inv _ hn
  have h₃ : Aᵀ * R = 1 := by
    simpa only [transpose_mul,Angle.sym hr,transpose_one] using congrArg Matrix.transpose h₂
  have h₄ : R * Aᵀ = 1 := by
    simpa only [transpose_mul,Angle.sym hr,transpose_one] using congrArg Matrix.transpose h₁
  refine ⟨A,R,h₁,?_,?_⟩
  · rw [← he,← Matrix.mul_assoc,h₃,Matrix.one_mul,h₂]
  have hh : C * (A * Aᵀ) = 1 := by
    rw [← he,← Matrix.mul_assoc,Matrix.mul_assoc R R A,h₂,Matrix.mul_one,h₄]
  calc
    _ = C⁻¹ * (C * (A * Aᵀ)) := by
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne'),
        Matrix.one_mul]
    _ = C⁻¹ := by rw [hh,Matrix.mul_one]

theorem design_nonneg (V : Submodule ℝ (X → ℝ)) :
    ∃ (p : X → ℝ) (B : Matrix X (Fin (finrank ℝ V)) ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ LinearMap.range B.mulVecLin = V ∧
      (∀ v w, ∑ i, p i * ((B *ᵥ v) i * (B *ᵥ w) i) = v ⬝ᵥ w) ∧
      (∀ i, B i ⬝ᵥ B i ≤ (finrank ℝ V : ℝ)) := by
  obtain ⟨F⟩ := Angle.frameOfSpace V
  have ho := Periods.orthonormal F
  obtain ⟨p,hp,hs,hc,hd,hv⟩ := design_weights F.B ho
  obtain ⟨A,R,hR,h₁,h₂⟩ := whiten hc hd
  refine ⟨p,F.B * A,hp,hs,?_,?_,?_⟩
  · apply le_antisymm
    · rintro b ⟨v,rfl⟩
      apply F.image.le
      refine ⟨F.B *ᵥ A *ᵥ v,?_⟩
      rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,
        Matrix.mul_assoc F.B F.Bᵀ F.B,ho,Matrix.mul_one]
    intro u hu
    refine ⟨R *ᵥ F.Bᵀ *ᵥ u,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,
      Matrix.mul_assoc F.B A R,hR,Matrix.mul_one]
    exact F.fix hu
  · intro v w
    have hh := cov_pair F.B p (A *ᵥ v) (A *ᵥ w)
    rw [dotProduct_comm (A *ᵥ v),dotProduct_mulVec,← mulVec_transpose,
      mulVec_mulVec,mulVec_mulVec,h₁,one_mulVec,dotProduct_comm w v] at hh
    rw [← mulVec_mulVec,← mulVec_mulVec,hh]
    exact sum_congr rfl fun i _ => by
      rw [dotProduct_comm (A *ᵥ v)]
      rfl
  intro i
  have hh : (F.B * A) i = Aᵀ *ᵥ F.B i := by
    rw [mulVec_transpose]
    rfl
  rw [hh,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,h₂,
    dotProduct_comm]
  simpa only [Fintype.card_fin] using hv i

theorem design (V : Submodule ℝ (X → ℝ)) :
    ∃ (p : X → ℝ) (B : Matrix X (Fin (finrank ℝ V)) ℝ),
      (∑ i, p i) = 1 ∧ LinearMap.range B.mulVecLin = V ∧
      (∀ v w, ∑ i, p i * ((B *ᵥ v) i * (B *ᵥ w) i) = v ⬝ᵥ w) ∧
      (∀ i, B i ⬝ᵥ B i ≤ (finrank ℝ V : ℝ)) := by
  obtain ⟨p,B,_,h⟩ := design_nonneg V
  exact ⟨p,B,h⟩

end LogRank.Halo
