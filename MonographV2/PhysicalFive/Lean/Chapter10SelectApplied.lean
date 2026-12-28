import Chapter10SelectResult
import SevenCenters39

/-! The original four-wall conclusion and the retained-cluster assertion
use the very same seven centers, signed chart and finite witnesses. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open Physical45.CompensationRoots.Chosen
open Selection (assign mask)
open Retained (Node embed atWalls ChamberCounts total)
open Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

theorem pair_index_correct : ∀ s : Finset (Fin 3), s.card = 2 →
    {MF25.FinitePair.left (Retained.pairIndex s),
      MF25.FinitePair.right (Retained.pairIndex s)} = s := by decide +kernel

def SelectionScope (y : Center) (z : Roots) (r : AtRoot z)
    (W : Params → Transition45.Shape) (U : Set Marks45.Chart) (I : Finset (Fin 3)) :=
  ∃ E ⊆ U, IsOpen E ∧ (∀ i : Node I, sites z (embed i) ∈ E) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := mask I t
      let p := (current z r d).p
      p = assign z.x0 (finitePos z) d ∧
      Selection.errors z.x0 (finitePos z) p.param = d ∧
      p.target z.x0 9 = 4 ∧ adjusted z r d = rootParams (p.target z.x0) ∧
      atWalls I (W (adjusted z r d)) ∧
      ∀ σ, ChamberCounts (Sys y) validChart (Shp y) positionProduct W E (adjusted z r d) I σ

theorem selected_after_centers {y : Center} {z : Roots} (r : AtRoot z)
    {W S : Params → Transition45.Shape} {L : Fin 3 → Active →L[ℝ] ℝ}
    {b : Family Marks45.Chart} {u : Site → Set Marks45.Chart} {ρ : ℝ}
    (g : Germs y (actualW z) (sites z) L W b u S ρ)
    (hw : Witnessed ρ S b (Shp y) positionProduct (0,along0 (actualW z))) :
    ∀ I, SelectionScope y z r W (⋃ i,u i) I := by
  have hU (i : Site) : (⋃ j,u j) ∈ 𝓝 (sites z i) :=
    (isOpen_iUnion fun j => (g.op j).1).mem_nhds (mem_iUnion.mpr ⟨i,(g.op i).2⟩)
  exact retained_transitions z r g.data (sites_contact z) (sites_mixed z) hU g.signed hw

/-- Precisely the two inputs of the original reduction, with the local
selection result and the original assertion on ordinary coefficients. -/
theorem original_with_selection (y : Center)
    (tests : ∀ z : Roots, AtRoot z → ∃ L, DifferentialInputs y z L)
    (rays : ∀ z : Roots, AtRoot z → ∀ L, DifferentialInputs y z L →
      ∀ W b u S ρ, Germs y (actualW z) (sites z) L W b u S ρ →
        Witnessed ρ S b (Shp y) positionProduct (0,along0 (actualW z))) :
    ∃ (z : Roots) (r : AtRoot z) (W : Params → Transition45.Shape)
        (b : Family Marks45.Chart) (u : Site → Set Marks45.Chart)
        (S : Params → Transition45.Shape) (ρ : ℝ),
      FirstOrdinaryScope y (actualW z) W b u S ρ ∧
      (∀ I, SelectionScope y z r W (⋃ i,u i) I) ∧
      ∀ n : Fin 11, ∃ I σ, total I σ = n.val ∧
        SelectionScope y z r W (⋃ i,u i) I := by
  obtain ⟨z,r⟩ := root_exists
  obtain ⟨L,h⟩ := tests z r
  obtain ⟨W,b,u,S,ρ,g,old⟩ := (h.at_centers r).original_germs
  have hw := rays z r L h W b u S ρ g
  have a := selected_after_centers r g hw
  refine ⟨z,r,W,b,u,S,ρ,old hw,a,?_⟩
  intro n
  obtain ⟨I,σ,eq⟩ := Retained.all_eleven n
  exact ⟨I,σ,eq,a I⟩

#print axioms selected_after_centers
#print axioms original_with_selection
end
end MF25.Crossing44.Reconstructed
