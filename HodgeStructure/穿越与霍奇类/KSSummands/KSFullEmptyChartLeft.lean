import KSFullEmptyChartRows

namespace KSEmptyChart
open CategoryTheory
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSNetwork (directRegular)
open KSCocycleRows (positive)
open KSCrossGrid (left)
open KSUntie (twistFor)


theorem missingLeft (L : KSSeed.LatticeMap) (p : V) (s : Vertex)
    (h : planeMap 4 p ∉ levelSet (vertex false s)) :
    absent 4 p (left (positive L) s) := by
  have g := outside (twistFor false) (directRegular L) p
  have w : planeMap 4 ((twistFor false).axis.f p)=KSPatch.onBase false (planeMap 4 p) :=
    KSTurning.atBase _ _ _ _
  rw [w] at g
  obtain ⟨a,t,u,e⟩ := g
  fin_cases s
  · exact (h (KSPieces.full0 false _)).elim
  · exact (h (KSPieces.full1 false _)).elim
  · exact t false ((KSIncidence.west false _ false).not.mpr h)
  · exact u false ((KSIncidence.east false _ false).not.mpr h)
  · exact u true ((KSIncidence.east false _ true).not.mpr h)
  · exact t true ((KSIncidence.west false _ true).not.mpr h)
  · exact a ((KSIncidence.first false _).not.mpr h)
  exact e ((KSIncidence.last false _).not.mpr h)

end
end KSEmptyChart