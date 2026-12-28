module

public import LogRank.CrossChoice

/-! Replace the entire sample average by one covariance frame chosen before the tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


open Angle

def gramMean (A : Y → Matrix H I ℝ) (U : Finset Y) : Matrix H H ℝ :=
  Matrix.of fun i j => avg U (fun y => (A y * (A y)ᵀ) i j)

omit [Fintype H] in
theorem gram_slice (A : Y → Matrix H I ℝ) (U : Finset Y) (i j : H) :
    gramMean A U i j = ∑ k, covariance (fun y => (A y).col k) U i j := by
  simp only [gramMean,covariance,of_apply,Matrix.mul_apply,
    transpose_apply,col_apply,avg_sum]

theorem gram_psd (A : Y → Matrix H I ℝ) (U : Finset Y) :
    (gramMean A U).PosSemidef := by
  have he : gramMean A U = ∑ k, covariance (fun y => (A y).col k) U := by
    ext i j
    rw [gram_slice,Matrix.sum_apply]
  rw [he]
  exact posSemidef_sum _ fun _ _ => covariance_psd _ _

theorem gram_trace (A : Y → Matrix H I ℝ) (U : Finset Y) :
    (gramMean A U).trace = avg U (fun y => mass (A y)) := by
  simp only [gramMean,trace,mass,diag_apply,of_apply,avg_sum]

variable {R : Matrix H H ℝ}

theorem gram_test (he : R * Rᵀ = gramMean A U) (D : Matrix Z H ℝ) :
    mass (D * R) = avg U (fun y => mass (D * A y)) := by
  have hh (G : Matrix H H ℝ) :
      (D*G*Dᵀ).trace = ∑ z, ∑ i, ∑ j, D z i * (D z j * G i j) := by
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hb {W : Type} [Fintype W] (M : Matrix H W ℝ) :
      mass (D*M) = (D*(M*Mᵀ)*Dᵀ).trace := by
    rw [mass,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D M]
  simp only [hb,he,hh,avg_sum,avg_mul,gramMean,of_apply]

structure ProbeFrame (A : Y → Matrix H I ℝ) (U : Finset Y) (R : Matrix H H ℝ) : Prop where
  pos : R.PosSemidef
  gram : R * Rᵀ = gramMean A U
  budget : mass R ≤ 1

theorem frame_for (hu : U.Nonempty) (ha : ∀ y, mass (A y) ≤ 1) :
    ∃ R, ProbeFrame A U R := by
  classical
  obtain ⟨R,h₁,h₂⟩ := root_exists (gram_psd A U)
  have he : R*Rᵀ = gramMean A U := by rw [sym h₁,h₂]
  refine ⟨R,h₁,he,?_⟩
  rw [mass,he,gram_trace]
  exact avg_le hu fun i _ => ha i

theorem ProbeFrame.measured (h : ProbeFrame A U R) (Q : Matrix Z (H × L) ℝ)
    (w : L → ℝ) : probe Q R w = avg U (fun i => probe Q (A i) w) := by
  simp only [probe_mass,gram_test h.gram]

end LogRank.Moment
