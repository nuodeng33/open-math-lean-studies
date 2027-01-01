import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

namespace LiftWitness

/-- A relative class maps onto the ordinary kernel. The ambiguity is a boundary.
The relative trace has a chosen section, compatible with the boundary. -/
structure Diagram (A V R D : Type*) [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] where
  ch : A →+ V
  boundary : A →+ R
  probe : R →+ V
  place : V →+ R
  forget : R →+ D
  retract : ∀ b, probe (place b) = b
  product : ∀ x, boundary x = place (ch x)
  onto : Function.Surjective forget
  exact₀ : ∀ u, forget u = 0 ↔ ∃ x, boundary x = u

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

def emit : V →+ D := d.forget.comp d.place

theorem emit_iff (b : V) : emit d b = 0 ↔ ∃ x, d.ch x = b := by
  change d.forget (d.place b) = 0 ↔ _
  rw [d.exact₀]
  constructor
  · rintro ⟨x,h⟩
    rw [d.product] at h
    have hx := congrArg d.probe h
    exact ⟨x, by rwa [d.retract, d.retract] at hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,d.product x⟩

theorem ambiguity (u v : R) :
    d.forget u = d.forget v ↔ ∃ x, d.place (d.ch x) = u-v := by
  rw [← sub_eq_zero, ← map_sub, d.exact₀]
  simp only [d.product]

end LiftWitness
