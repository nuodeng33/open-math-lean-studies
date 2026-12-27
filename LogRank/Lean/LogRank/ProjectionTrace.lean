module

public import LogRank.MarginProtocol
public import Mathlib.LinearAlgebra.Trace

/-! Project the coordinate axes to the column space. The total
squared norm equals the dimension of that space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.OrthogonalBound

open Matrix Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem trace (P : Matrix X X ℝ) (h : P * P = P) : P.trace = (P.rank:ℝ) := by
  have he : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = _
    rw [← mulVecLin_mul,h]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ he).trace
  rwa [trace_mulVecLin_eq,finrank_range_mulVecLin] at ht

theorem make (A : Matrix X Y ℝ) :
    ∃ P : Matrix X X ℝ, P*A = A ∧ ∑ i, ∑ j, P i j ^ 2 = (A.rank:ℝ) := by
  classical
  choose c hc using fun x : X => Ridge.split_orthogonal A (Pi.single x 1)
  let U := (Matrix.of c)ᵀ
  let P := A * U
  have hm : Aᵀ * P = Aᵀ := by
    ext i x
    have h := hc x
    rw [mulVec_sub,mulVec_mulVec,sub_eq_zero,mulVec_single_one] at h
    rw [show P = A*U from rfl,← Matrix.mul_assoc]
    exact congrFun h.symm i
  have hu : Pᵀ * A = A := by
    have he := congrArg Matrix.transpose hm
    rwa [transpose_mul,transpose_transpose] at he
  have hy : Pᵀ * P = P := by
    calc
      _ = Pᵀ * (A*U) := rfl
      _ = A*U := by rw [← Matrix.mul_assoc,hu]
  have hsym : Pᵀ = P := by
    have he := congrArg Matrix.transpose hy
    rw [transpose_mul,transpose_transpose] at he
    exact he.symm.trans hy
  rw [hsym] at hy hu
  have hh : P.rank = A.rank := le_antisymm (rank_mul_le_left A U)
    ((congrArg Matrix.rank hu).ge.trans (rank_mul_le_left P A))
  refine ⟨P,hu,?_⟩
  rw [← hh,← trace P hy]
  calc
    _ = (P*Pᵀ).trace := by simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]
    _ = P.trace := by rw [hsym,hy]

end LogRank.OrthogonalBound
