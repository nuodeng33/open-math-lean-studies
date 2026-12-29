module

public import RankCompetition.TR05.JetEdgeRatio
public import RankCompetition.TR05.JetTriangleLiftMargin

/-!
Estimate the number of copies that fit after removing the largest three factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

variable {a b c j l w u t r q k z : ℕ}
variable {P : ℕ}

/-- It suffices to check the margin at c = a+b-1. -/
theorem margin (h₀ : 32 ≤ a ∨ 96 ≤ b) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : a+b-1 ≤ c) (hu : u ≤ b) (hl : c < a+b-2+u)
    (hw : 0 < w) (hs : u ≤ w*(a-1)) (hx : 5 ≤ w*a) :
    let P := a+b+c-2+u
    ∃ z, 0<z ∧ z ≤ w ∧ P*(P+z*a) ≤ z*(a*b*c) := by
  intro P
  let x := a+b-1
  let h := a+b-2+u
  have h₁ : 0<x := by unfold x;omega
  have h₂ : h+c=P := by unfold P h;omega
  have h₃ : h+x ≤ 3*x := by unfold x h;omega
  have reach (z) (hv : (h+x)*(h+x+z*a) ≤ z*(a*b*x)) :
      P*(P+z*a) ≤ z*(a*b*c) := by
    rw [← h₂,← mul_assoc]
    apply transfer h₁ hc hl.le
    rwa [mul_assoc]
  by_cases hg : 32 ≤ a
  · exact ⟨1,by omega,hw,reach 1 (narrow h₃ (by unfold x;omega)
      (wide hg hab (by unfold x;omega)))⟩
  have ht : 96 ≤ b := by omega
  have h₄ : h+x ≤ 4*b := by unfold h x;omega
  have h₅ : h+x ≤ 2*b+3*(w*a) := by
    have := Nat.mul_le_mul_left w (Nat.sub_le a 1)
    have := Nat.mul_le_mul_right a hw
    unfold h x
    omega
  have hv := Triangle.Lift.long ht h₄ h₅ hx
  refine ⟨w,hw,le_rfl,reach _ ?_⟩
  have h₆ : h+x+w*a ≤ h+x+2*(w*a) := by omega
  refine ((Nat.mul_le_mul_left _ h₆).trans hv).trans ?_
  nlinarith only [Nat.mul_le_mul_left (w*a*b) (show b≤x by unfold x;omega)]

end RankCompetition.TR05.Jet.Edge
