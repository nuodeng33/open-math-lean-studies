import KSFullAnchorChartRows

namespace KSAnchorChart
open CategoryTheory KSAnchor
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSNetwork (directRegular)
open KSCocycleRows (positive)
open KSCrossGrid (left)
open KSUntie (twistFor)

def degree : Vertex → ℤ := ![0,0,1,1,1,1,2,2]

theorem activeLeft (L : KSSeed.LatticeMap) (p : V) (s : Vertex)
    (h : planeMap 4 p ∈ levelSet (vertex false s)) :
    sees 4 p (left (positive L) s) (degree s) := by
  have g := five (twistFor false) (directRegular L) p
  have w : planeMap 4 ((twistFor false).axis.f p)=KSPatch.onBase false (planeMap 4 p) :=
    KSTurning.atBase _ _ _ _
  rw [w] at g
  obtain ⟨a,t,c,u,e⟩ := g
  fin_cases s
  · exact c false
  · exact c true
  · exact t false ((KSIncidence.west false _ false).mpr h)
  · exact u false ((KSIncidence.east false _ false).mpr h)
  · exact u true ((KSIncidence.east false _ true).mpr h)
  · exact t true ((KSIncidence.west false _ true).mpr h)
  · exact a ((KSIncidence.first false _).mpr h)
  exact e ((KSIncidence.last false _).mpr h)

end
end KSAnchorChart