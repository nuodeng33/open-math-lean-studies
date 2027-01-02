module

public import LogRank.ArcBandOrthogonal
public import LogRank.PrismLiftProbe

/-! Restore the original target after postcomposing the sample by any contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DriftCut

open Matrix Moment Square
open scoped Classical
variable {H I J L N : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype N]
    {P : Matrix H H ℝ} {R : Matrix H J ℝ} {D : Matrix H N ℝ}
    {A : Matrix H I ℝ} {S : Matrix L I ℝ} {u ω : ℝ}

theorem directed {B : Matrix H L ℝ} (hp : Pᵀ = P) (he : D * Dᵀ = (P * R) * (P * R)ᵀ)
    (h : opLE (Dᵀ * B) u) : Cost (Rᵀ * P * B) (u^2) := by
  intro w
  have hh := h w
  rw [test_cov,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc D,he,transpose_mul,hp] at hh
  change test (Rᵀ * P * B) w ≤ u^2 * (w ⬝ᵥ w)
  rw [test_cov,transpose_mul,transpose_mul,hp,transpose_transpose]
  simpa only [Matrix.mul_assoc] using hh

theorem restore (hp : Pᵀ = P) (hR : Angle.mass R ≤ 1)
    (he : D * Dᵀ = (P * R) * (P * R)ᵀ)
    (ht : ∀ v, test Aᵀ (v - P *ᵥ v) ≤ ω^2 * (v ⬝ᵥ v))
    (hu : 0 ≤ u) (hω : 0 ≤ ω) (hs : Contractive S)
    (h : opLE (Dᵀ * (A * Sᵀ)) u) : opLE (Rᵀ * (A * Sᵀ)) (u+ω) := by
  have ha : Cost (Aᵀ * (1-P)) (ω^2) := by
    intro v
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec]
    exact ht v
  have hb := ha.transp (sq_nonneg _)
  rw [transpose_mul,transpose_transpose,transpose_sub,transpose_one,hp] at hb
  have hc : Cost (Rᵀ * ((1-P) * A * Sᵀ)) (ω^2) := by
    have hh := (cost_one (PrismLift.input_short hR)).comp
      (hb.comp (cost_one hs.trans) (sq_nonneg _)) zero_le_one
    simpa only [one_mul,mul_one] using hh
  have hd := Fast.Arc.cost_add_sq hu hω (directed hp he h) hc
  rw [Matrix.mul_assoc Rᵀ,Matrix.mul_assoc (1-P),← Matrix.mul_add,
    ← Matrix.add_mul,add_sub_cancel,Matrix.one_mul] at hd
  exact hd

end LogRank.DriftCut
