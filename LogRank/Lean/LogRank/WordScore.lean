module

public import LogRank.RealBarrier

/-! The transfer lower bound is a linear test on the entire
matrix. Its coefficients do not depend on a factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

def assess (F : Matrix X Y ℝ) (P : Bits d → X → ℝ) (Q : Bits d → Y → ℝ) :=
  avg (fair _) fun x => avg (fair _) fun y => (-hits x y)*pair F (P x) (Q y)

def assessOne (F : Matrix X Y ℝ) (P : Bool → X → ℝ) (Q : Bool → Y → ℝ) :=
  avg (fair _) fun i => avg (fair _) fun j => (-(sign i * sign j))*pair F (P i) (Q j)

theorem assessOne_le (ht : Relative F n T) {P : Bool → X → ℝ} {Q : Bool → Y → ℝ}
    (hp : ∀ i, Mass (P i)) (hq : ∀ j, Mass (Q j)) : assessOne F P Q ≤ gap T P Q := by
  refine le_trans (le_of_eq ?_) (gap_two ht hp hq)
  norm_num [assessOne,avg_bit,sign]
  ring

variable {P' : Bits (d+1) → X → ℝ} {Q' : Bits (d+1) → Y → ℝ}

theorem assess_head (F : Matrix X Y ℝ) (P' : Bits (d+1) → X → ℝ) (Q' : Bits (d+1) → Y → ℝ) :
    assess F P' Q' = avg (fair Bool) (fun i => assess F (prefixAt P' i) (suffixes Q')) +
      avg (fair (Bits d)) (fun y => assessOne F (initials P') (fun j => prefixAt Q' j y)) := by
  let f := fun (i j : Bool) (x y : Bits d) =>
    pair F (prefixAt P' i x) (prefixAt Q' j y)
  have ht (i : Bool) (x y : Bits d) :
      avg (fair Bool) (fun j => -hits (Fin.cons i x) (Fin.cons j y) * f i j x y) =
      -hits x y * pair F (prefixAt P' i x) (suffixes Q' y) +
      avg (fair Bool) (fun j => -(sign i * sign j) * f i j x y) := by
    simp only [hits_head,neg_add_rev,add_mul,avg_plus,avg_scale,suffixes,mix_right,f]
  have he (i : Bool) (x : Bits d) :
      avg (fair _) (fun z => -hits (Fin.cons i x) z * pair F (prefixAt P' i x) (Q' z)) =
      avg (fair _) (fun y => -hits x y * pair F (prefixAt P' i x) (suffixes Q' y)) +
      avg (fair _) (fun y => avg (fair _) (fun j => -(sign i * sign j) * f i j x y)) := by
    rw [avg_head,avg_swap,← avg_plus]
    exact congrArg (avg _) (funext fun y => ht i x y)
  rw [assess,avg_head]
  change avg (fair Bool) (fun i => avg (fair (Bits d)) (fun x => avg (fair _)
      (fun z => -hits (Fin.cons i x) z * pair F (prefixAt P' i x) (Q' z)))) = _
  simp only [he,avg_plus]
  congr 1
  simp only [assessOne,initials,mix_left,← avg_scale]
  rw [avg_swap (fair (Bits d)) (fair Bool)]
  refine congrArg (avg (fair Bool)) (funext fun i => ?_)
  rw [avg_swap]
  refine congrArg (avg (fair (Bits d))) (funext fun y => ?_)
  rw [avg_swap]

end LogRank.Saddle
