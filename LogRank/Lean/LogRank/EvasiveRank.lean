module

public import LogRank.PolarShifts
public import LogRank.PublicReferences
public import LogRank.RankDropBalanced

/-! Use the sum of both color ranks, so one leaf pays only for its own color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def colors (f : X → Y → Bool) := (bitMatrix f).rank + (bitMatrix (flipBits f)).rank

theorem rows (p : X → Bool) (g : Bool → X → Y → Bool) :
    (bitMatrix (fun x y => g (p x) x y)).rank ≤
      (bitMatrix (g false)).rank + (bitMatrix (g true)).rank := by
  let D (b : Bool) := Matrix.diagonal (fun x => if p x = b then (1:ℝ) else 0)
  have he : bitMatrix (fun x y => g (p x) x y) =
      D false * bitMatrix (g false) + D true * bitMatrix (g true) := by
    ext x y
    cases h : p x <;> simp [D,diagonal_mul,h]
  rw [he]
  exact (Contexts.add_rank _ _).trans (Nat.add_le_add (rank_mul_le_right _ _)
    (rank_mul_le_right _ _))

theorem join (p : X → Bool) (g : Bool → X → Y → Bool) :
    colors (fun x y => g (p x) x y) ≤ colors (g false) + colors (g true) := by
  have hh := rows p g
  have he := rows p (fun b => flipBits (g b))
  change (bitMatrix (flipBits (fun x y => g (p x) x y))).rank ≤ _ at he
  unfold colors
  omega

theorem transpose (f : X → Y → Bool) : colors (Function.swap f) = colors f := by
  exact congrArg₂ Nat.add (swap_rank f) (swap_rank (flipBits f))

omit [Fintype Y] in
theorem rank_twice (f : X → Y → Bool) : 2*(commMatrix f).rank ≤ colors f + 1 := by
  have ht := flip_rank_le (flipBits f)
  rw [flipBits_flip] at ht
  rw [matrix_eq,colors]
  omega

end LogRank.Evasive
