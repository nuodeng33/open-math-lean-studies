import PoleFrame

/-! A single numerical condition dominates every order in the infinite tail. -/
namespace PolePowers
open scoped Pointwise
variable {S : Type*} [CommRing S]

namespace Probe

variable (p : Probe S)

def Scale : Prop :=
  (p.n+p.l+1)*p.s + p.c + p.m + (p.l+1)*((p.k+2)*p.L) < p.d

theorem allOrders (h : p.Scale) : p.Budget := by
  intro r hr
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show p.l+1 ≤ r from hr)
  have le : (p.k+2)*p.L ≤ p.d := by
    have haux := Nat.mul_le_mul_right ((p.k+2)*p.L) (show 1 ≤ p.l+1 by omega)
    unfold Scale at h
    rw [one_mul] at haux
    omega
  have step := Nat.mul_le_mul_left a le
  unfold Scale at h
  rw [ha]
  linarith only [step,h]

end Probe

theorem stableSubsystem {p : Probe S} (u : Entry p) (scale : p.Scale) :
    ∃ f : Fin p.k → S, p.Cut (Set.range f) ∧
      (∀ x ∈ Set.range f, p.w x ≤ p.L) ∧
      ∀ H ∈ Ideal.span (Set.range f) ^ 2, ∀ r, H ^ (r+1) ∈ p.E r :=
  u.affine (p.allOrders scale)

end PolePowers
