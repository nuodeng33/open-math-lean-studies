module

public import LogRank.SlotSmoothScalar

/-! The Sylvester equation bounds the operator even on a singular
parent covariance. The explicit right factor kills the nullspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotSmooth

open Finset Matrix Angle StatePick BinaryGrowth
open scoped Classical
variable {I : Type} [Fintype I] {M : ℝ} {T R G V : Matrix I I ℝ}

private theorem eigen_le (hp : 0 < M) (ht : Tᵀ = T) (hr : Rᵀ = R)
    (hf : V = G * R) (he : T * (T * V) + M • (V * (R*R)) = M • (T*R))
    {z : I → ℝ} (hz : z ⬝ᵥ z = 1) {d : ℝ} (hd : (Vᵀ * V) *ᵥ z = d • z) :
    d ≤ M := by
  rcases (nn (R *ᵥ z)).eq_or_lt with h|h
  · have hh : R *ᵥ z = 0 := dotProduct_self_eq_zero.mp h.symm
    have h0 := congrArg (fun v => z ⬝ᵥ v) hd
    change z ⬝ᵥ ((Vᵀ*V) *ᵥ z) = z ⬝ᵥ (d • z) at h0
    rw [hf,← mulVec_mulVec,← mulVec_mulVec,hh,mulVec_zero,mulVec_zero,dotProduct_zero,
      dotProduct_smul,smul_eq_mul,hz,mul_one] at h0
    exact h0 ▸ hp.le
  have hv : (V *ᵥ z) ⬝ᵥ (V *ᵥ ((R*R) *ᵥ z)) = d * ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hd,smul_dotProduct,smul_eq_mul,
      ← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hr]
  have hs := congrArg (fun N : Matrix I I ℝ => (V *ᵥ z) ⬝ᵥ (N *ᵥ z)) he
  simp only [add_mulVec,smul_mulVec,← mulVec_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul] at hs
  rw [← mulVec_mulVec] at hv
  rw [hv,dotProduct_mulVec _ T,← mulVec_transpose,ht,
    dotProduct_mulVec (V *ᵥ z) T (R *ᵥ z),← mulVec_transpose,ht,
    dotProduct_comm (T *ᵥ (V *ᵥ z)) (R *ᵥ z)] at hs
  have hw := nn (T *ᵥ (V *ᵥ z) - M • (R *ᵥ z))
  rw [variance] at hw
  apply le_of_mul_le_mul_right _ h
  apply le_of_mul_le_mul_left _ hp
  linarith only [hw,hs,nn (T *ᵥ (V *ᵥ z)),mul_pos (sq_pos_of_pos hp) h]

theorem control [DecidableEq I] (hp : 0 < M) (ht : Tᵀ = T) (hr : Rᵀ = R)
    (hf : V = G * R) (he : T * (T * V) + M • (V * (R*R)) = M • (T*R)) :
    (M • (1 : Matrix I I ℝ) - Vᵀ * V).PosSemidef := by
  obtain ⟨O,d,h₁,h₂,_,hd⟩ := decompose (transpose_pos V)
  have hu : M • (1 : Matrix I I ℝ) = rebuild O (M • (fun _ => (1 : ℝ))) := by
    rw [rebuild,diagonal_smul,diagonal_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h₁]
  rw [hu,hd,rebuild_sub]
  apply build_pos
  intro i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one]
  apply sub_nonneg.mpr
  let z : I → ℝ := O *ᵥ Pi.single i 1
  have hz : z ⬝ᵥ z = 1 := by
    unfold z
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h₂,one_mulVec,
      single_dotProduct,Pi.single_eq_same,one_mul]
  apply eigen_le hp ht hr hf he hz
  unfold z
  rw [mulVec_mulVec,hd,rebuild,Matrix.mul_assoc _ Oᵀ,h₂,Matrix.mul_one,
    ← mulVec_mulVec,diagonal_mulVec_single]
  rw [← mulVec_smul]
  congr 1
  ext j
  by_cases h : j = i <;> simp [h]

end LogRank.SlotSmooth
