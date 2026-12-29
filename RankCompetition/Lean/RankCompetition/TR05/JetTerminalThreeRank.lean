module

public import RankCompetition.TR05.JetTerminalCycle
public import Mathlib.Tactic.Linarith

/-!
Bounds for the integer rank in the three-row problem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RankCompetition.TR05.Jet.Terminal.Three

variable {a b r H d x y z w : ℕ}

/-- The deficits on the two sides are H = 2a-r and d = r-b. -/
structure Budget (a b r H d : ℕ) : Prop where
  left : 3 ≤ a
  side : a+2 ≤ b
  sum : H+r = 2*a
  right : d+b = r
  positive : 0 < d
  gap : 2 ≤ H
  half : 3*a ≤ 2*r
  cost : (a+H)*d+r ≤ H*r

theorem above_half (ha : 3 ≤ a) (hb : a+2 ≤ b)
    (h : 3*a*b < (r+1)*(a+b+1)) : 3*a ≤ 2*r := by
  by_contra! hn
  have hm := Nat.mul_le_mul_right (a+b+1) (show 2*(r+1) ≤ 3*a+1 by omega)
  have hi := Nat.mul_le_mul_left (3*a-1) hb
  have he : 3*a-1+1 = 3*a := by omega
  nlinarith only [ha,h,hm,hi,congrArg (fun t : ℕ => t*(a+2)) he,
    congrArg (fun t : ℕ => t*b) he]

theorem below_twice (hr : b < r) (h : r*(a+b+1) ≤ 3*a*b) : r+2 ≤ 2*a := by
  by_contra! hn
  have hh := Nat.mul_le_mul_right b (show 2*a ≤ r+1 by omega)
  nlinarith only [h, hh, Nat.mul_lt_mul_of_pos_right hr (Nat.succ_pos a)]

theorem budget (ha : 3 ≤ a) (hb : a+2 ≤ b) (hr : b < r)
    (he : r = 3*a*b/(a+b+1)) : Budget a b r (2*a-r) (r-b) := by
  have hc : r*(a+b+1) ≤ 3*a*b := he ▸ Nat.div_mul_le_self _ _
  have ht : 3*a*b < (r+1)*(a+b+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < a+b+1)).mp (by rw [← he]; omega)
  have hh := below_twice hr hc
  have h₁ : 2*a-r+r = 2*a := by omega
  have h₂ : r-b+b = r := by omega
  refine ⟨ha,hb,h₁,h₂,by omega,by omega,above_half ha hb ht,?_⟩
  nlinarith only [hc,congrArg (fun t : ℕ => t*r) h₁,congrArg (fun t : ℕ => t*b) h₁,
    congrArg (fun t : ℕ => t*(a+(2*a-r))) h₂]

theorem Budget.left_bound (G : Budget a b r H d) : 3*H ≤ r := by
  have := G.sum
  have := G.half
  omega

theorem Budget.right_bound (G : Budget a b r H d) : 3*d+3 ≤ r := by
  have h₁ := G.left_bound
  have h₂ : 3*H ≤ a+H := by have := G.sum; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H by have := G.gap; omega)
  nlinarith only [G.cost,h₁,Nat.mul_le_mul_right d h₂]

end RankCompetition.TR05.Jet.Terminal.Three
