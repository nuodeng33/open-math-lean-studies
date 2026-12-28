module

public import LogRank.LimitedDirections

/-! If every center fails to have two large collections of
nearby directions then the whole grid is small. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

theorem Test.exception (ht : Test f b z T) (hn : ¬ Grid.HasSquare f m)
    (hx : f x y = b) : 1 ≤ cost f b T z m x y := by
  have hh : (rowSet f b T z x y).card < m ∨ (colSet f b T z x y).card < m := by
    by_contra! h
    exact hn (ht.square hx h.1 h.2)
  rcases hh with h|h
  · rw [cost,ite_eq_left ⟨hx,h⟩]
    omega
  rw [cost,ite_eq_left (show f x y = b ∧ (colSet f b T z x y).card < m from ⟨hx,h⟩)]
  omega

theorem no_square (z : Bool → ℝ) (T : Bool → Potential X Y)
    (ht : ∀ b, Test f b (z b) (T b)) (hs : ∀ b, Sparse f b (T b) (z b) k)
    (hn : ¬ Grid.HasSquare f m) :
    Fintype.card X*Fintype.card Y ≤
      2*(Fintype.card Y*(k*(2*m)) + Fintype.card X*(k*(2*m))) := by
  let C := fun b => cost f b (T b) (z b) m
  have hh (x : X) (y : Y) : 1 ≤ C false x y + C true x y := by
    cases h : f x y with
    | false => exact (ht false).exception hn h |>.trans (Nat.le_add_right _ _)
    | true => exact (ht true).exception hn h |>.trans (Nat.le_add_left _ _)
  have hu := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hh x y
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib] at hu
  rw [two_mul]
  exact hu.trans (Nat.add_le_add ((hs false).total m) ((hs true).total m))

def Fits (f : X → Y → Bool) (k : ℕ) :=
  ∀ b, ∃ z T, Test f b z T ∧ Sparse f b T z k

theorem Fits.square {g : Fin n → Fin n → Bool} (h : Fits g k) (hs : 8*k*m < n) :
    Grid.HasSquare g m := by
  by_contra hn
  choose z U hu ht using h
  have hh := no_square z U hu ht hn
  rw [Fintype.card_fin] at hh
  apply (Nat.mul_lt_mul_of_pos_left hs (Nat.zero_le _ |>.trans_lt hs)).not_ge
  exact hh.trans_eq (by ring)

end LogRank.Corners
