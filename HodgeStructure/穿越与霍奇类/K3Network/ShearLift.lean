import ShearTurn
import Mathlib.Algebra.Group.Prod

namespace KSShear

variable {B : Type} [AddCommGroup B]

def twist (c : ℤ) (u : B × B) : B × B := (u.1, u.2 - c • u.1)

def bridge (c : ℤ) (δ u : B × B) : B × B :=
  (u.1, c • u.1 - ((u.2 + δ.2) - c • (u.1 + δ.1)))

theorem twist_inj (c : ℤ) : Function.Injective (twist (B:=B) c) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  simp only [twist, Prod.mk.injEq] at h ⊢
  obtain ⟨rfl,e⟩ := h
  exact ⟨rfl,sub_left_injective e⟩

theorem marked (c : ℤ) (δ u : B × B) :
    twist c (bridge c δ u) = ((twist c u).1, -(twist c (u+δ)).2) := by
  simp [bridge, twist]

theorem bridge_inj (c : ℤ) (δ : B × B) :
    Function.Injective (bridge c δ) := by
  intro u v huv
  have h := congrArg (twist c) huv
  rw [marked, marked, Prod.mk.injEq] at h
  have h₁ : u.1 = v.1 := h.1
  have h₂ : twist c (u+δ) = twist c (v+δ) :=
    Prod.ext (congrArg (fun x => x + δ.1) h₁) (neg_inj.mp h.2)
  exact add_right_cancel ((twist_inj c) h₂)

end KSShear