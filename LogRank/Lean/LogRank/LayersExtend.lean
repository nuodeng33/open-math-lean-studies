module

public import LogRank.LayersPrice

/-! Extension by zero preserves the column inequalities without spending extra rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

variable [Fintype X]

theorem zero_line (h : E.PosSemidef) (i : X) (hi : E i i ≤ 0) (j : X) : E i j = 0 := by
  obtain ⟨B,hB⟩ := frame h
  rw [← hB,gram_entry] at hi
  have hz := dotProduct_self_eq_zero.mp (le_antisymm hi (Angle.nn _))
  rw [← hB,gram_entry,hz,zero_dotProduct]

variable (P : X → Prop) [DecidablePred P]

def pad (B : Matrix (Subtype P) (Subtype P) ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => if hi : P i then if hj : P j then B ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def place : Matrix X (Subtype P) ℝ :=
  Matrix.of fun i j => if hi : P i then (if (⟨i,hi⟩ : Subtype P) = j then 1 else 0) else 0

theorem pad_eq (B : Matrix (Subtype P) (Subtype P) ℝ) :
    pad P B = place P * B * (place P)ᵀ := by
  ext i j
  by_cases hi : P i
  · by_cases hj : P j
    · simp [pad,place,Matrix.mul_apply,hi,hj,eq_comm]
    simp [pad,place,Matrix.mul_apply,hi,hj]
  simp [pad,place,Matrix.mul_apply,hi]

theorem pad_width (B : Matrix (Subtype P) (Subtype P) ℝ) :
    (pad P B).rank ≤ B.rank := by
  rw [pad_eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem pad_pos {B : Matrix (Subtype P) (Subtype P) ℝ} (hb : B.PosSemidef) :
    (pad P B).PosSemidef := by
  rw [pad_eq, ← conjTranspose_eq_transpose_of_trivial (place P)]
  exact hb.mul_mul_conjTranspose_same _

theorem pad_joint {B C : Matrix (Subtype P) (Subtype P) ℝ}
    (h : Halo.Joint (fun i : Subtype P => f i.val) B C) :
    Halo.Joint f (pad P B) (pad P C) := by
  refine ⟨pad_pos P h.left, pad_pos P h.right, fun y => ?_⟩
  have he : pad P B - signChange f y (pad P C) =
      pad P (B - signChange (fun i : Subtype P => f i.val) y C) := by
    ext i j
    by_cases hi : P i <;> by_cases hj : P j <;>
      simp [pad,signChange,hi,hj,Paths.signed]
  rw [he]
  exact pad_pos P (h.remainder y)

end LogRank.Layers
