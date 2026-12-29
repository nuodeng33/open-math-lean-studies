module

public import RankCompetition.TR05.JetTerminalThreeRank

/-!
Margins at the ordinary terminal width and at the width reduced by one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RankCompetition.TR05.Jet.Terminal.Three

variable {a b r H d x y z w : ℕ}

/-- Sizes of a source, its immediate successor and its last receiver. -/
def Balanced (r x y z : ℕ) : Prop :=
  x+y+z = r ∧ r ≤ 3*x+2 ∧ 3*x ≤ r+2 ∧ r ≤ 3*y+2 ∧ 3*y ≤ r+2 ∧
    r ≤ 3*z+2 ∧ 3*z ≤ r+2

theorem Budget.margin (G : Budget a b r H d) (B : Balanced r x y z)
    (hw : w+z = a) : w*d < H*x := by
  unfold Balanced at B
  have hH := G.left_bound
  have hd := G.right_bound
  have bound (i j : ℕ) (hx : r ≤ 3*x+i) (hz : r ≤ 3*z+j)
      (hgap : i*H+j*d < r) : w*d < H*x := by
    have ht : 3*w ≤ a+H+j := by have := G.sum; omega
    nlinarith only [G.cost,hgap,Nat.mul_le_mul_left H hx,Nat.mul_le_mul_right d ht]
  by_cases hx : r ≤ 3*x+1
  · by_cases hz : r ≤ 3*z+1
    · exact bound 1 1 hx hz (by omega)
    · exact bound 0 2 (by omega) (by omega) (by omega)
  · exact bound 2 0 (by omega) (by omega) (by omega)

/-- When y is larger than z, the smaller width is at the primary.
A positive excess gives x > w. -/
theorem Budget.reduced (G : Budget a b r H d) (B : Balanced r x y z)
    (hy : z < y) (hw : w+y = a) (h : w < x) : w*d+x < H*x := by
  by_cases hd : d < H
  · have h₁ := Nat.mul_lt_mul_of_pos_right h G.positive
    have h₂ := Nat.mul_le_mul_right x (show d+1 ≤ H from hd)
    nlinarith only [h₁,h₂]
  unfold Balanced at B
  have ht : 3*w+1 ≤ a+H := by have := G.sum; omega
  have hx : r ≤ 3*x+1 := by omega
  have hH : H-1+1 = H := by have := G.gap; omega
  have hc : (a+H)*d ≤ (H-1)*r := by
    nlinarith only [G.cost,congrArg (fun t : ℕ => t*r) hH]
  have h₁ := Nat.mul_le_mul_left (H-1) hx
  have h₂ := Nat.mul_le_mul_right d ht
  nlinarith only [hc,h₁,h₂,hH,le_of_not_gt hd,congrArg (fun t : ℕ => t*x) hH]

/-- If the excess is zero, the terminal only has to accommodate the radial columns. -/
theorem Budget.plain (G : Budget a b r H d) (B : Balanced r x y z)
    (hx : x+y = a) : x ≤ (a-z)*(b-y-z) := by
  unfold Balanced at B
  have hs := G.sum
  have hH := G.left_bound
  have hd := G.right_bound
  have hp := G.gap
  have hr := G.right
  have hdH : d < H := by
    by_contra! he
    have h₁ := Nat.mul_le_mul_right H (show r ≤ a+H+2 by omega)
    have h₂ := Nat.mul_le_mul_left (a+H) he
    nlinarith only [G.cost,h₁,h₂,show 2*H < r by omega]
  rw [show a-z = H by omega,show b-y-z = x-d by omega]
  have h₁ := Nat.mul_le_mul_left H (show x-H+1 ≤ x-d by omega)
  have h₂ := Nat.mul_le_mul_right (x-H) (show 1 ≤ H by omega)
  nlinarith only [h₁,h₂,show x-H+H=x by omega]

end RankCompetition.TR05.Jet.Terminal.Three
