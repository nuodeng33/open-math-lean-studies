import FirstPolePrimal
import FirstPoleCaps

/-! Reading the remaining entries with a zero constant in the
degree-twelve factor. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem tracked_projection {V P : K[X]} (hp : projectedAt A τ V P)
    (v : tracked A τ D V) (p : (parityGrade A.valuation (A.valuation τ)).Good P)
    (h : ∀ j, j=0 ∨ j=1 ∨ j=2 ∨ j=4 ∨ j=8 → view A τ P j∈D) :
    tracked A τ D P := by
  refine ⟨p,?_⟩
  intro i
  by_cases e : i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=8
  · exact h i e
  change view A τ P i∈D
  rw [hp i (by omega)]
  exact D.mul_mem (h 8 (by decide)) (v.2 _)

theorem tracked_zero_lower {T V W L : K[X]} (hn : τ≠0) (hs : A.valuation τ<1)
    (eq : T=L+V*W) (hz : T.coeff 0=0) (hl : L.natDegree≤6)
    (v : tracked A τ D V) (w : tracked A τ D W)
    (l : (parityGrade A.valuation (A.valuation τ)).Good L)
    (h : ∀ i, 1 ≤ i → i≤6 → view A τ L i∈D) :
    tracked A τ D L := by
  apply tracked_degree hl l
  intro i hi
  by_cases a : 1 ≤ i
  · exact h i a hi
  have := show i=0 by omega
  subst i
  have b := v.mul hn hs w
  rw [eq,coeff_add] at hz
  have e := layer_add hn (l 0) (b.1 0)
  rw [hz,layer_zero] at e
  rw [view,eq_neg_of_add_eq_zero_left e.symm]
  exact D.neg_mem (b.2 0)

#print axioms tracked_projection
#print axioms tracked_zero_lower
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
