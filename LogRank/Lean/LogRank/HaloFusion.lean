module

public import LogRank.WeavePowers
public import Mathlib.Analysis.Matrix.Order

/-! Two positive kernels can realize all the column signs at once. Under entrywise multiplication their defects multiply. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

def signChange (f : X → Y → Bool) (y : Y) (O : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => Paths.signed f i y * Paths.signed f j y * O i j

structure Joint (f : X → Y → Bool) (E O : Matrix X X ℝ) : Prop where
  left : E.PosSemidef
  right : O.PosSemidef
  remainder : ∀ y, (E - signChange f y O).PosSemidef

def both (E O G H : Matrix X X ℝ) := E ⊙ G + O ⊙ H

def split (E O G H : Matrix X X ℝ) := E ⊙ H + O ⊙ G

theorem exact_product (f : X → Y → Bool) (y : Y) (E O G H : Matrix X X ℝ) :
    both E O G H - signChange f y (split E O G H) =
      (E - signChange f y O) ⊙ (G - signChange f y H) := by
  ext i j
  simp only [both, split, signChange, Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply, hadamard_apply]
  have h : (Paths.signed f i y * Paths.signed f j y)^2 = 1 := by
    rw [mul_pow, Angle.sign_square, Angle.sign_square, one_mul]
  linear_combination -O i j * H i j * h

theorem Joint.fuse (h : Joint f E O) (k : Joint f G H) :
    Joint f (both E O G H) (split E O G H) := by
  refine ⟨(h.left.hadamard k.left).add (h.right.hadamard k.right),
    (h.left.hadamard k.right).add (h.right.hadamard k.left), ?_⟩
  intro y
  rw [exact_product]
  exact (h.remainder y).hadamard (k.remainder y)

def full (X : Type) : Matrix X X ℝ := Matrix.of fun _ _ => 1

theorem joint_zero (f : X → Y → Bool) : Joint f (full X) 0 := by
  have h : (full X).PosSemidef := by
    simpa [full, vecMulVec] using
      Matrix.posSemidef_vecMulVec_self_star (fun _ : X => (1 : ℝ))
  refine ⟨h, Matrix.PosSemidef.zero, fun y => ?_⟩
  have h0 : signChange f y 0 = 0 := by ext; simp [signChange]
  rwa [h0, sub_zero]

def shells (E O : Matrix X X ℝ) : ℕ → Matrix X X ℝ × Matrix X X ℝ
  | 0 => (full X, 0)
  | n + 1 =>
    let q := shells E O n
    (both q.1 q.2 E O, split q.1 q.2 E O)

theorem Joint.shells_joint (h : Joint f E O) (n : ℕ) :
    Joint f (shells E O n).1 (shells E O n).2 := by
  induction n with
  | zero => exact joint_zero f
  | succ n ih => exact ih.fuse h

end LogRank.Halo
