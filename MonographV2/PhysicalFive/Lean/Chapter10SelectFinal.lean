import Chapter10SelectComplete
import SevenActualFinal
import ActualBothMinors

/-! A single real tuple of marks and a single real matrix family supply both
nonzero minors, the original crossing and all retained local selections. -/
namespace MF25.Crossing44
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four SevenPlace
open MF25.Crossing44.Reconstructed MF25.RayJet
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 1000000

theorem nil_physical44_first_with_selection :
    ∃ (z : Roots) (r : AtRoot z) (V : RealMatrices39),
      (∀ i, V i * chartMatrix (flatModel z i) = 1) ∧
      CrossingMatrices z (inverseFamily V) ∧
      (jetRowMatrix (inverseFamily V)).det ≠ 0 ∧
      (extendedReal (inverseFamily V)).det ≠ 0 ∧
      ∀ y : Center, ∃ (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
        (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
        (∀ i, sites z i ∈ u i) ∧
        SevenData (Sys y) validChart (discMap sigmaCLM piCLM)
          (rootParams (actualW z)) (sites z) W b ∧
        SignedNeighborhood W S (0,along0 (actualW z)) (init4 (actualW z)) ρ
          (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b) ∧
        Witnessed ρ S b (Shp y) positionProduct (0,along0 (actualW z)) ∧
        FirstOrdinaryScope y (actualW z) W b u S ρ ∧
        (∀ I, ExhaustiveScope y z r W (⋃ i,u i) I) ∧
        ∀ n : Fin 11, ∃ I σ, Retained.total I σ = n.val ∧
          ExhaustiveScope y z r W (⋃ i,u i) I := by
  obtain ⟨z,V,r,hV,h,h₄,h₅⟩ := exists_both_minors
  refine ⟨z,r,V,hV,h,h₄,h₅,?_⟩
  intro y
  obtain ⟨W,b,u,S,ρ,op,data,signed,hw,first,sel,_⟩ := h.original_with_selection r y
  refine ⟨W,b,u,S,ρ,op,data,signed,hw,first,fun I => (sel I).exhaustive,?_⟩
  intro n
  obtain ⟨I,σ,eq⟩ := Retained.all_eleven n
  exact ⟨I,σ,eq,(sel I).exhaustive⟩

#print axioms nil_physical44_first_with_selection
end
end MF25.Crossing44
