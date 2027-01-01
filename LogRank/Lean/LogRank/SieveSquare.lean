module

public import LogRank.SieveFrame

/-! The list rank of a family of orthogonal projections is at most the squared dimension of the joint support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



open Module
theorem rangeMatrix {W : LogRank.Angle.Functions H} (M : Y → Matrix H H ℝ)
    (hs : ∀ i, (M i)ᵀ = M i)
    (hm : ∀ i j, (M i).col j ∈ W) :
    listRank (fun i => flat (M i)) ≤ finrank ℝ W ^ 2 := by
  obtain ⟨P⟩ := LogRank.Angle.frameOfSpace W
  have he (i) : P.op * M i = M i := by
    ext k j
    exact congrFun (P.fix (hm i j)) k
  have hi (i) : M i * P.op = M i := by
    simpa only [transpose_mul,hs,P.trans] using congrArg Matrix.transpose (he i)
  let D : Matrix (H × H) (Fin (finrank ℝ W) × Fin (finrank ℝ W)) ℝ :=
    Matrix.of fun x y => P.B x.1 y.1 * P.B x.2 y.2
  let c := fun i => flat (P.Bᵀ * M i * P.B)
  have hx : (fun i => flat (M i)) = (fun i => D *ᵥ c i) := by
    funext i
    have hy : M i = P.B * (P.Bᵀ * M i * P.B) * P.Bᵀ := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ P.B P.Bᵀ]
      change M i = P.op * M i * P.op
      rw [he,hi]
    ext ⟨j,k⟩
    simp only [D,c,flat,mulVec,dotProduct,of_apply,Fintype.sum_prod_type]
    conv_lhs => rw [hy]
    generalize P.Bᵀ * M i * P.B = N
    rw [Matrix.mul_assoc P.B]
    simp only [Matrix.mul_apply,transpose_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro _ _
    apply sum_congr rfl
    intro _ _
    ring
  rw [hx]
  exact (listRank_generated D c).trans (by simp [sq])

theorem basisTarget_square {V : Y → LogRank.Angle.Functions H}
    (P : ∀ i, LogRank.Angle.Frame (V i))
    {W : LogRank.Angle.Functions H} (hW : ∀ i, V i ≤ W) :
    listRank (fun i => flat (basisTarget (P i) t a)) ≤ finrank ℝ W ^ 2 :=
  rangeMatrix _ (fun i => by rw [basisTarget,transpose_smul,(P i).trans])
    (fun i j => hW i (Submodule.smul_mem _ _ ((P i).member j)))

end LogRank.Sieve
