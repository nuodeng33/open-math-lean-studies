import FirstPoleBoundRead
import FirstPoleEvenLabels
import FirstPoleJetTrace
import FirstPoleLowFactor

/-! Recover the shifted quartic without using the second coefficient
of the octic. A translation by a tracked polynomial preserves
membership coefficient by coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2010000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem tracked_wbar_slots (hn : τ≠0) (hs : A.valuation τ<1)
    {V W : K[X]} (v6 : known A τ D 6 (V.coeff 6))
    (v5 : known A τ D 5 (V.coeff 5)) (w : tracked A τ D W) :
    tracked A τ D (wbar V W) := by
  let g := traceGrade A hn hs D
  have b := (trace_iff hn hs _).mpr w
  have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
    rw [sub_eq_add_neg]
    exact g.add (g.period (by decide) v6) (g.neg (b 2))
  have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
    rw [sub_eq_add_neg]
    exact g.add (g.period (by decide) v5) (g.neg (b 1))
  apply (trace_iff hn hs _).mp
  exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
    (by simpa only [pow_one] using g.mono h1)


theorem tracked.shadows {G : K[X]} (g : tracked A τ D G) (j : ℕ) :
    written D (shadow A τ G j) := by
  intro i
  rw [shadow_coeff]
  exact g.2 _

theorem translated_slot (hn : τ≠0) {V B U : K[X]}
    (hv : (parityGrade A.valuation (A.valuation τ)).Good V)
    (hb : (parityGrade A.valuation (A.valuation τ)).Good B)
    (eq : V-B=U) (t : tracked A τ D U) (i : ℕ) :
    view A τ V i∈D ↔ view A τ B i∈D := by
  have e : view A τ V i-view A τ B i∈D := by
    rw [view,view,←layer_sub hn (hv i) (hb i),←coeff_sub,eq]
    exact t.2 i
  constructor
  · intro x
    have h := D.sub_mem x e
    rwa [sub_sub_cancel] at h
  intro x
  have h := D.add_mem e x
  rwa [sub_add_cancel] at h

theorem odd_octic_slots {B : K[X]} (hb : Centered B 8)
    (h1 : view A τ B 1∈D) (h3 : view A τ B 3∈D) (h5 : view A τ B 5∈D) :
    written D (shadow A τ B 1) := by
  have ob : (shadow A τ B 1).natDegree≤2 :=
    (shadow_center (n:=4) hb (by decide)).2.2
  apply written.capped ob
  intro i hi
  rw [shadow_coeff]
  interval_cases i
  · exact h1
  · exact h3
  · exact h5

#print axioms tracked_wbar_slots
#print axioms translated_slot
#print axioms odd_octic_slots
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
