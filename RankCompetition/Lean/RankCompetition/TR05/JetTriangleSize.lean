module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Sqrt

/-!
Separate the exact row inequality into two binary increments, a square difference and a constant.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
/-- Write the two longer axes as 2q+x and 2q+y. The third axis
has c rows, each of size q or q+1. -/
structure Sizes (a b c q r x y s : ℕ) : Prop where
  pos : 3 ≤ c
  order : c ≤ a
  lt : a < b
  width : b+2 ≤ a+c
  first : a = 2*q+x
  second : b = 2*q+y
  sum : r = c*q+s
  rem : s < c
  large : 2 ≤ q
  budget : r*(a+b+c-2) ≤ a*b*c
  floor : a*b < (q+1)*(a+b+c-2)

def Bill (x y q s z e f l l' : ℕ) : Prop :=
  s+2 + e*(2*q-1) + f*(2*q+x+y-2) + l^2 ≤ (z+1)*q+x*y + (l')^2

variable (D : Sizes a b c q r x y s)
include D

theorem Sizes.xy : x < y := by
  have := D.lt
  rw [D.first,D.second] at this
  omega

theorem Sizes.phase_min : y+2 ≤ x+c := by
  have := D.width
  rw [D.first,D.second] at this
  omega

theorem Sizes.pay {e f l l' : ℕ} (hz : x+y+2=c+z) (he : e ≤ 1) (hf : f ≤ 1)
    (hb : Bill x y q s z e f l l') :
    r + ((q+e-1)^2+1) + l^2 ≤ (a-(q+f))*(b-(q+f))+(q+f)+(l')^2 := by
  have hi := D.large
  have hj : q-1+1=q := by omega
  have hh : 2*q-1+1=2*q := by omega
  have hv : 2*q+x+y-2+2=2*q+x+y := by omega
  have ht := congrArg (fun t => t*q) hz
  unfold Bill at hb
  rw [D.first,D.second,D.sum]
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;>
    simp only [add_zero,zero_mul,one_mul,Nat.add_sub_cancel] at * <;>
    try rw [show 2*q+x-(q+1)=q-1+x by omega,show 2*q+y-(q+1)=q-1+y by omega]
  all_goals try rw [show 2*q+x-q=q+x by omega,show 2*q+y-q=q+y by omega]
  all_goals
    have hx := congrArg (fun w => w*x) hj
    have hy := congrArg (fun w => w*y) hj
    have hw := congrArg (fun w => w*w) hj
    nlinarith only [hb,ht,hh,hv,hj,hx,hy,hw]

theorem Sizes.remainder (hz : x+y+2=c+z) :
    s*(4*q+x+y+(c-2)) ≤ c*(q*z+x*y) := by
  have hc := D.pos
  have h := D.budget
  rw [D.sum,D.first,D.second,show 2*q+x+(2*q+y)+c-2=4*q+x+y+(c-2) by omega] at h
  have hx := congrArg (fun t => c*q*t) (show x+y=c-2+z by omega)
  nlinarith only [h,hx]

theorem Sizes.remainder_floor (hz : x+y+2=c+z) :
    q*z+x*y < 4*q+x+y+(c-2) := by
  have hc := D.pos
  have h := D.floor
  rw [D.first,D.second,show 2*q+x+(2*q+y)+c-2=4*q+x+y+(c-2) by omega] at h
  have hx := congrArg (fun t => q*t) (show x+y=c-2+z by omega)
  nlinarith only [h,hx]

end RankCompetition.TR05.Jet.Triangle
