module

public import RankCompetition.TR05.JetEdgeFloor

/-!
A monotone capacity estimate and two product bounds for many extra axes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

variable {a b c j l w u t r q k z : ℕ}
variable {x h d : ℕ}

/-- Throughout the indicated range, division by the last side only
decreases the cost of the repeated block construction. -/
theorem transfer (hx : 0<x) (hxc : x ≤ c) (hc : c ≤ h)
    (hw : (h+x)*(h+x+d) ≤ z*x) : (h+c)*(h+c+d) ≤ z*c := by
  apply Nat.le_of_mul_le_mul_left _ hx
  have h₁ : c*x ≤ h*h := Nat.mul_le_mul hc (hxc.trans hc)
  have h₂ : c*x ≤ h*h+h*d := h₁.trans (Nat.le_add_right _ _)
  have h₃ := Nat.mul_le_mul_left (c-x) h₂
  have he := Nat.sub_add_cancel hxc
  nlinarith only [h₃,Nat.mul_le_mul_left c hw,
    congrArg (fun v => v*(h*h+h*d)) he,congrArg (fun v => v*(c*x)) he]

theorem floor_option (ha : 2 ≤ a) (hab : a ≤ b) (hb : 6 ≤ b) (hu : u ≤ b)
    (hc : c < a+b-2+u) :
    a*b%2=0 ∨ 2*c+2 ≤ a*b ∨ (a=3 ∧ b≤3*u) := by
  by_cases ht : a=2 ∨ a=4
  · left
    rcases ht with rfl|rfl <;> omega
  right
  by_cases he : a=3
  · subst a;omega
  by_cases hf : a=5
  · subst a;omega
  have := Nat.mul_le_mul_right b (by omega : 6≤a)
  omega

theorem triple_large (hb : 96 ≤ b) (hu : b ≤ 3*u)
    (hc : c < 3+b-2+u) (hd : u^2 ≤ 2*d+(3-1)*u) :
    (3+b+c-2+u)^2*c ≤ d*(3*b*c) := by
  have h₁ : u^2 ≤ 3*d := by
    have hx : 6*u ≤ u^2 := by nlinarith [show 6≤u by omega]
    omega
  have h₂ : (3+b+c-2+u)^2 ≤ 3*b*d := by
    nlinarith only [Nat.pow_le_pow_left (show 3+b+c-2+u ≤ 9*u by omega) 2,h₁,
      Nat.mul_le_mul_right d hb,Nat.zero_le d]
  refine (Nat.mul_le_mul_right c h₂).trans ?_
  exact le_of_eq (by rw [mul_comm _ d, mul_assoc])

theorem many (h₀ : 32 ≤ a ∨ 96 ≤ b) (ha : 2 ≤ a) (hab : a ≤ b) (hu : b ≤ u)
    (ht : 2*u ≤ d) (hc : c < a+b-2+u) (hd : u^2 ≤ 2*d+(a-1)*u) :
    (a+b+c-2+u)^2*c ≤ d*(a*b*c) := by
  suffices (a+b+c-2+u)^2 ≤ a*b*d by
    exact (Nat.mul_le_mul_right c this).trans_eq (by rw [mul_comm _ d, mul_assoc])
  by_cases h : 2*(a-1) ≤ u
  · have h₁ : u^2 ≤ 4*d := by
      nlinarith only [hd,Nat.mul_le_mul_right u h]
    have hg : 144 ≤ a*b := by
      rcases h₀ with h₀ | h₀
      · exact le_trans (by decide : 144 ≤ 32*32) (Nat.mul_le_mul h₀ (h₀.trans hab))
      exact le_trans (by decide : 144 ≤ 2*96) (Nat.mul_le_mul ha h₀)
    nlinarith only [Nat.pow_le_pow_left (show a+b+c-2+u ≤ 6*u by omega) 2,h₁,
      Nat.mul_le_mul_right d hg]
  have h₁ : 32 ≤ a := by omega
  have h₂ : (a+b+c-2+u)^2 ≤ 64*b*b := by
    nlinarith only [Nat.pow_le_pow_left (show a+b+c-2+u ≤ 8*b by omega) 2]
  nlinarith only [h₂,Nat.mul_le_mul (Nat.mul_le_mul_right b h₁) (show 2*b≤d by omega)]

end RankCompetition.TR05.Jet.Edge
