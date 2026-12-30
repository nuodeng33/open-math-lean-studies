module

public import LogRank.SubspaceFrame

/-! A real positive semidefinite matrix has a Gram factor with exactly its rank many columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Matrix

theorem frame {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (h : A.PosSemidef) : ∃ V : Matrix X (Fin A.rank) ℝ, V * Vᵀ = A := by
  rw [← Matrix.finrank_range_mulVecLin]
  obtain ⟨F⟩ := Angle.frameOfSpace (LinearMap.range A.mulVecLin)
  have hl : F.op * A = A := by
    ext i j
    have hj : A.col j ∈ LinearMap.range A.mulVecLin :=
      ⟨Pi.single j 1, mulVec_single_one _ _⟩
    exact congrFun (F.fix hj) i
  have hr : A * F.op = A := by
    simpa only [transpose_mul, Angle.sym h, F.trans] using congrArg Matrix.transpose hl
  have hc : (F.Bᵀ * A * F.B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same F.B
  obtain ⟨R, hp, he⟩ := Angle.root_exists hc
  refine ⟨F.B * R, ?_⟩
  calc
    F.B * R * (F.B * R)ᵀ = F.B * (R * R) * F.Bᵀ := by
      simp only [transpose_mul, Angle.sym hp, Matrix.mul_assoc]
    _ = F.op * A * F.op := by
      simp only [he, Angle.Frame.op, Matrix.mul_assoc]
    _ = A := by rw [hl, hr]

end LogRank.Halo
