import Gate481
import Output481

namespace MultiplicationBudget.DropUnion.Twisted481
open Set StructureCompetition.RealProjection StructureCompetition.SemiGeometry

/-- One target and one genuine projector, for each prescribed full dimensional
semialgebraic part of the compact union. -/
theorem select_generic481 {S : Set Mat33} (hs : Semi (fun P => P ∈ S))
    (ho : S ⊆ OmegaUnion) (hd : 25 ≤ dimension S) :
    ∃ (P : Mat33) (p : E32), P ∈ S ∧ P ∉ actualFrontierUnion ∧
      0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧ matVec33 P p = p := by
  obtain ⟨s,U,hU,n,r⟩ := choose_gate481 hs ho hd
  obtain ⟨w,m,t,i⟩ := positive_input481 s hU n
  exact ⟨normProj25 s (normGatePart33 w), normIncidence33 s w, (r _ m).1, (r _ m).2, t,
    independent_output481 s w i, output_fixed481 s w⟩

#print axioms select_generic481
end MultiplicationBudget.DropUnion.Twisted481
