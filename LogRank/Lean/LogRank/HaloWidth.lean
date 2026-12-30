module

public import LogRank.SubspaceFrame
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The rank of an entrywise product is bounded by the product of the ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Matrix
open scoped Kronecker

private theorem rank_split {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) :
    ∃ L : Matrix X (Fin A.rank) ℝ, ∃ R : Matrix (Fin A.rank) X ℝ, L * R = A := by
  rw [← Matrix.finrank_range_mulVecLin]
  obtain ⟨F⟩ := Angle.frameOfSpace (LinearMap.range A.mulVecLin)
  refine ⟨F.B, F.Bᵀ * A, ?_⟩
  rw [← Matrix.mul_assoc]
  ext i j
  have hj : A.col j ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single j 1, mulVec_single_one _ _⟩
  exact congrFun (F.fix hj) i

theorem width {X : Type} [Fintype X] [DecidableEq X] (A B : Matrix X X ℝ) :
    (A ⊙ B).rank ≤ A.rank * B.rank := by
  obtain ⟨L, R, ha⟩ := rank_split A
  obtain ⟨U, V, hb⟩ := rank_split B
  have he : A ⊙ B = ((L ⊗ₖ U) * (R ⊗ₖ V)).submatrix (fun x => (x,x)) (fun x => (x,x)) := by
    rw [← Matrix.mul_kronecker_mul, ha, hb]
    rfl
  rw [he]
  refine (rank_submatrix_le _ _ _).trans ((rank_mul_le_left _ _).trans ?_)
  exact (L ⊗ₖ U).rank_le_card_width.trans_eq (by rw [Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin])

theorem unit_width {X : Type} [Fintype X] [DecidableEq X] :
    (Matrix.of fun _ _ : X => (1 : ℝ)).rank ≤ 1 := by
  have h : (Matrix.of fun _ _ : X => (1 : ℝ)) =
      vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : X => (1 : ℝ)) := by
    ext i j
    rw [of_apply, vecMulVec_apply, one_mul]
  rw [h]
  exact rank_vecMulVec_le _ _

end LogRank.Halo
