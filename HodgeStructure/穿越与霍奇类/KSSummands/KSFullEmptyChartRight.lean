import KSFullEmptyChartLeft

namespace KSEmptyChart
open CategoryTheory
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSNetwork (oppositeRegular)
open KSCocycleRows (negative)
open KSCrossGrid (right)
open KSUntie (twistFor)


theorem missingRight (L : KSSeed.LatticeMap) (p : V) (s : Vertex)
    (h : planeMap 5 p ∉ levelSet (vertex true s)) :
    absent 5 p (right (negative L) s) := by
  have g := outside (twistFor true) (oppositeRegular L) p
  have w : planeMap 5 ((twistFor true).axis.f p)=KSPatch.onBase true (planeMap 5 p) :=
    KSTurning.atBase _ _ _ _
  rw [w] at g
  obtain ⟨a,t,u,e⟩ := g
  fin_cases s
  · exact (h (KSPieces.full0 true _)).elim
  · exact (h (KSPieces.full1 true _)).elim
  · exact u false ((KSIncidence.west true _ false).not.mpr h)
  · exact t false ((KSIncidence.east true _ false).not.mpr h)
  · exact t true ((KSIncidence.east true _ true).not.mpr h)
  · exact u true ((KSIncidence.west true _ true).not.mpr h)
  · exact e ((KSIncidence.first true _).not.mpr h)
  exact a ((KSIncidence.last true _).not.mpr h)

end
end KSEmptyChart