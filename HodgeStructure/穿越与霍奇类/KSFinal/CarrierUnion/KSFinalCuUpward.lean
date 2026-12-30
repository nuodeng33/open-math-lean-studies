import KSFinalCuVectors
import Mathlib.Order.Minimal
import Mathlib.Order.WellQuasiOrder

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (U : T → (I → ℕ) → Prop)

def front (t : T) : Set (I → ℕ) := {b | Minimal (U t) b}

omit [DecidableEq I] [Fintype T] in
theorem finite (t : T) : (front U t).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)

abbrev Labels := Σ t, ↥(front U t)

def need (j : Labels U) : I → ℕ := j.2.val

noncomputable instance fronts (t : T) : Fintype ↥(front U t) :=
  (finite U t).fintype

omit [DecidableEq I] [Fintype T] in
theorem cover (up : ∀ t a b, U t a → a ≤ b → U t b) (t : T) (b : I → ℕ) :
    (∃ j : Labels U, j.1 = t ∧ need U j ≤ b) ↔ U t b := by
  constructor
  · rintro ⟨⟨s,v⟩,rfl,h⟩
    exact up _ _ _ v.property.1 h
  intro hb
  obtain ⟨a,le,p⟩ := exists_minimal_le_of_wellFoundedLT (U t) b hb
  exact ⟨⟨t,a,p⟩,rfl,le⟩

/-- Every finite family of upward sets missing the origin can be
encoded simultaneously, with no bound on the budgets tested. -/
theorem simultaneous (up : ∀ t a b, U t a → a ≤ b → U t b)
    (zero : ∀ t, ¬ U t 0) :
    ∃ (d : ∀ j, Slots (need U) j → ℤ) (m : T → ℤ),
      (∀ j s, 4 ≤ d j s ∧ 4 ∣ d j s) ∧
      (∀ t, 4 ≤ m t ∧ 4 ∣ m t) ∧ Function.Injective m ∧
      ∀ t b, Feasible (paint (need U)) d (m t) b ↔ U t b := by
  classical
  have nz (j : Labels U) : need U j ≠ 0 := by
    intro e
    exact zero _ (e ▸ (show U j.1 (need U j) from j.2.property.1))
  obtain ⟨d,m,a,c,e,h⟩ := encode (need U) nz (fun j => j.1)
  exact ⟨d,m,a,c,e,fun t b => (h t b).trans (cover U up t b)⟩

end CarrierUnion
end KSFinal
