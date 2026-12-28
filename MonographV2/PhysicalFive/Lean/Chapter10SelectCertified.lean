import Chapter10SelectApplied
import PhysicalJetCertified

/-! All adjusted selections for the same algebraic roots and the same seven
matrix witnesses as the original simultaneous transition theorem. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1000000

variable {z : Roots} {J : Site → Active →L[ℝ] Marks45.Chart}

theorem CrossingMatrices.original_with_selection
    (h : CrossingMatrices z J) (r : AtRoot z) (y : Center) :
    ∃ (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
        (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      (∀ i, sites z i ∈ u i) ∧
      SevenData (Sys y) validChart (discMap sigmaCLM piCLM)
        (rootParams (actualW z)) (sites z) W b ∧
      SignedNeighborhood W S (0,along0 (actualW z)) (init4 (actualW z)) ρ
        (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b) ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 (actualW z)) ∧
      FirstOrdinaryScope y (actualW z) W b u S ρ ∧
      (∀ I, SelectionScope y z r W (⋃ i,u i) I) ∧
      ∀ n : Fin 11, ∃ I σ, Retained.total I σ = n.val ∧
        SelectionScope y z r W (⋃ i,u i) I := by
  have d := h.inputs.differentials r y h.rank
  obtain ⟨W,b,u,S,ρ,g,old⟩ := (d.at_centers r).original_germs
  have hw := h.inputs.witnessed r g
  have a := selected_after_centers r g hw
  refine ⟨W,b,u,S,ρ,fun i => (g.op i).2,g.data,g.signed,hw,old hw,a,?_⟩
  intro n
  obtain ⟨I,σ,eq⟩ := Retained.all_eleven n
  exact ⟨I,σ,eq,a I⟩

#print axioms CrossingMatrices.original_with_selection
end
end MF25.Crossing44.Reconstructed
