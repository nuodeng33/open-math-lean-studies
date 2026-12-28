import SevenColumnAll
import RayMatricesResult

/-! The first simultaneous crossing in the original degree-44 chart.
Every finite row, the common choice of marks and the signed witnesses
are constructed before passing to ordinary target coefficients. -/
namespace MF25.Crossing44
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four MF25.Crossing44.Reconstructed
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

theorem nil_physical44_first (y : Center) :
    ∃ z : Roots, AtRoot z ∧
    ∃ (w : Cubic) (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
      (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      w = SevenActual.cubicTarget z.x0 ∧
      (∀ i,sites z i ∈ u i) ∧
      SevenData (Sys y) validChart (discMap sigmaCLM piCLM) ((0,along0 w),init4 w) (sites z) W b ∧
      SignedNeighborhood W S (0,along0 w) (init4 w) ρ
        (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b) ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w) ∧
      FirstOrdinaryScope y w W b u S ρ :=
  SevenPlace.original_from_rows SevenPlace.all_local_rows y

#print axioms nil_physical44_first
end
end MF25.Crossing44
