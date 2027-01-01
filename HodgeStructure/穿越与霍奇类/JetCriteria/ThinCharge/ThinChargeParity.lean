import ThinChargeDegree

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [DecidableEq X]

def signOp (u : X → ℤ) : Matrix X X ℂ := diagonal (fun i => (-1 : ℂ) ^ u i)

theorem sign_moves (u : X → ℤ) : Moves u u (signOp u) 0 := by
  intro i j h
  by_cases e : i = j
  · simp [e]
  · exact False.elim (h (diagonal_apply_ne _ e))

theorem sign_self (u : X → ℤ) : (signOp u)ᴴ = signOp u := by
  ext i j
  by_cases e : i=j
  · subst j
    rcases Int.even_or_odd (u i) with he|ho
    · simp [signOp, he.neg_one_zpow]
    · simp [signOp, ho.neg_one_zpow]
  · simp [signOp, diagonal_apply_ne _ e, diagonal_apply_ne _ (Ne.symm e)]

variable [Fintype X]

theorem sign_invol (u : X → ℤ) : signOp u * signOp u = 1 := by
  rw [signOp, diagonal_mul_diagonal]
  apply Eq.trans _ Matrix.diagonal_one
  apply congrArg Matrix.diagonal
  funext i
  rcases Int.even_or_odd (u i) with he|ho
  · simp [he.neg_one_zpow]
  · simp [ho.neg_one_zpow]

theorem sign_odd {D : Matrix X X ℂ} {u : X → ℤ} {l : ℤ}
    (hd : Moves u u D l) (hl : Odd l) : signOp u * D = -(D * signOp u) := by
  ext i j
  rw [signOp, diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases h : D i j = 0
  · simp [h]
  · rw [hd i j h, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hl.neg_one_zpow]
    simp [mul_comm]

end ThinCharge.Packet
