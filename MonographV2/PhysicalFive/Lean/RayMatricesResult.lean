import RayMatricesAssemble
import Blocks421

/-! Conditional final consumer. Its only arithmetic hypotheses are the
twenty-one actual rows. The matrix products are applied here. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44 MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

theorem matrices_from_rows (h : ∀ i j, LocalRow i j) {z : Roots} (r : AtRoot z) :
    ∃ (k : K) (u : Fin 3 → K) (V : RealMatrices39), Reduced z k u ∧
      (∀ i a b, FRed (V i a b) (tableInverse k u i a b)) ∧
      (∀ i, V i * chartMatrix (flatModel z i) = 1) ∧
      CrossingMatrices z (inverseFamily V) := by
  obtain ⟨k,u,hr⟩ := reduce_all z r
  obtain ⟨V,l,hv,c⟩ := hr.actual_matrices blocks_inverse (hr.matches h)
  exact ⟨k,u,V,hr,l,hv,c⟩

theorem original_from_rows (h : ∀ i j, LocalRow i j) (y : Center) :
    ∃ z : Roots, AtRoot z ∧
    ∃ (w : Cubic) (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
      (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      w = SevenActual.cubicTarget z.x0 ∧
      (∀ i,sites z i ∈ u i) ∧
      SevenData (Sys y) validChart (discMap sigmaCLM piCLM) ((0,along0 w),init4 w) (sites z) W b ∧
      SignedNeighborhood W S (0,along0 w) (init4 w) ρ
        (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b) ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w) ∧
      FirstOrdinaryScope y w W b u S ρ := by
  obtain ⟨z,r⟩ := root_exists
  obtain ⟨_,_,_,_,_,_,m⟩ := matrices_from_rows h r
  exact ⟨z,r,m.original r y⟩

#print axioms matrices_from_rows
#print axioms original_from_rows
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
