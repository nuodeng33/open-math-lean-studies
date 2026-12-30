import KSFullSingleTestAdaptive

namespace KSSingleTest
open CategoryTheory KSProductEnd KSPointUpper KSPointMiss
open scoped Matrix Manifold ContDiff
noncomputable section

open KSReceipt (Tables)
open KSPointPlan (sites count source)
open KSGrid (Labels)
open KSOctet (space)
open KSVisibleProduct (subset)
open scoped KSTag KSOctet KSRealStalk KSSlit
variable (D : Tables) {J : Type} [Fintype J]

def minimal (n : ℕ) :=
  ∃ t, sound t ∧ result (arrow D) t=true ∧ (path (arrow D) t).length≤n

theorem adaptive (n : ℕ) : minimal D n ↔ count≤n := by
  constructor
  · rintro ⟨t,h,a,b⟩
    exact (adaptiveLower D t h a).trans b
  intro h
  obtain ⟨t,a,b,c⟩ := adaptiveUpper D
  exact ⟨t,a,b,c.le.trans h⟩

def critical :=
  admissible (arrow D) ∧ stableTest (arrow D) ∧
  (∀ n, (∃ probe : Fin n → space, certificate probe (arrow D)) ↔ 16777216≤n) ∧
  (∀ n, (∃ probe : Fin n → space, unconditional probe (arrow D)) ↔ 16777216≤n) ∧
  (∀ n, minimal D n ↔ 16777216≤n) ∧
  (∀ n, n<16777216 → ∀ probe : Fin n → space, obstruction probe D) ∧
  ∀ n, ∀ probe : Fin n → space, certificate probe (arrow D) →
    ∀ u : Sources, ∃ j, probe j ∈ subset source u

theorem exactCost : critical D := by
  refine ⟨admissibleArrow D,strictArrow D,?_,?_,adaptive D,?_,?_⟩
  · intro n
    simpa only [Fintype.card_fin] using (threshold (J:=Fin n) D)
  · intro n
    simpa only [Fintype.card_fin] using (stronger (J:=Fin n) D)
  · intro n h probe
    exact deficit probe D (by rwa [Fintype.card_fin])
  exact fun _ probe => covers probe D

/-- The reference table is fixed before the test. The lower bound still
applies if the alternatives are required to have square zero and grade one.
No computability assumption is imposed on the decision rules. -/
theorem all :
    Nat.card Index=71651844 ∧
    (∃ D, critical D) ∧ (∀ D, critical D) ∧
    Function.Injective sites ∧ Fintype.card Labels=16777216 ∧
    ∀ D, unconditional sites (arrow D) := by
  obtain ⟨m,_,_⟩ := KSProductEnd.all
  obtain ⟨_,_,_,_,⟨E,_⟩,_⟩ := KSJointCuts.all
  exact ⟨m,⟨E,exactCost E⟩,exactCost,KSPointPlan.injective,KSPointPlan.size,upper⟩

end
end KSSingleTest