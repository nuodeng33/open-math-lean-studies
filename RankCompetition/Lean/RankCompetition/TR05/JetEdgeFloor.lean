module

public import RankCompetition.TR05.JetTwinRound

/-!
Rounding at the half-product threshold and the cost of the first extra axis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

variable {a b c j l w u t r q k z : ℕ}
variable {P M : ℕ}

/-- If the total cost exceeds twice the last size, a half-product frame
is long enough to start the repeated construction. -/
theorem floor_start (ha : 2≤a*b) (hc : 2*c<P) (hs : a*b%2=0 ∨ 2*c+2≤a*b) :
    a*b*c/P+1 ≤ a*b/2 := by
  have h : 2*(a*b/2)+a*b%2=a*b := Nat.div_add_mod _ _
  have he : a*b%2<2 := Nat.mod_lt _ (by decide)
  have h₁ := Nat.mul_le_mul_left (a*b/2) hc
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<P)).mpr
  rcases hs with hs|hs
  · rw [hs,add_zero] at h
    nlinarith only [h₁,congrArg (fun v => v*c) h,
      show 0<a*b/2 by omega]
  nlinarith only [h₁,congrArg (fun v => v*c) h,Nat.mul_le_mul_right c he.le,
    Nat.mul_le_mul_right c (show a*b%2≤1 by omega),show c<a*b/2 by omega]

theorem enough (ha : 2 ≤ a) (hb : 6 ≤ b) (hc : c ≤ b+a-1) :
    a*b%2=0 ∨ 2*c+2≤a*b := by
  rcases ha.eq_or_lt with h|h
  · left
    rw [←h]
    omega
  right
  nlinarith [show 2*c+2≤2*b+2*a by omega]

theorem wide (ha : 32 ≤ a) (hab : a ≤ b) (hc : c ≤ b+a-1) :
    16*c ≤ a*b := by
  have := Nat.mul_le_mul_right b ha
  omega

theorem narrow (hc : P ≤ 3*c) (hca : a ≤ c) (hw : 16*c ≤ a*b) :
    P*(P+1*a) ≤ 1*(a*b*c) := by
  have hu := Nat.mul_le_mul hc (show P+1*a ≤ 4*c by omega)
  nlinarith only [hu,Nat.mul_le_mul_right c hw,Nat.zero_le (c*c)]

end RankCompetition.TR05.Jet.Edge
