import KSFullSiteRanksCost

namespace KSSiteRanks
open CategoryTheory KSJet KSLocalOptimal KSResidue KSLocalSize
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSAnchorChart (degree)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSConductor (mapped)
open KSCrossGrid (left right)
open KSCocycleRows (positive negative)
open scoped KSSite KSProbe
variable {p : V} {K : Object p}

theorem both (L : KSSeed.LatticeMap) (p : V) (s : Vertex) :
    (planeMap 4 p ∈ levelSet (vertex false s) →
      least s ((mapped 4 p).obj (left (positive L) s))) ∧
    (planeMap 5 p ∈ levelSet (vertex true s) →
      least s ((mapped 5 p).obj (right (negative L) s))) :=
  ⟨fun h => exactSize s (KSMaterial.activeLeft L p s h),
    fun h => exactSize s (KSMaterial.activeRight L p s h)⟩

end
end KSSiteRanks