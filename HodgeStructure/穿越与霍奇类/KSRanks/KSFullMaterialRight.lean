import KSFullMaterialLeft

namespace KSMaterial
open CategoryTheory KSActiveChart
open scoped Matrix Manifold ContDiff
noncomputable section

open KSAnchorChart (degree)
open KSDeck (V planeMap)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSNetwork (oppositeRegular)
open KSCocycleRows (negative)
open KSCrossGrid (right)
open KSUntie (twistFor)


theorem activeRight (L : KSSeed.LatticeMap) (p : V) (s : Vertex)
    (h : planeMap 5 p ∈ levelSet (vertex true s)) :
    atRow 5 p (right (negative L) s) (degree s) := by
  have g := five (twistFor true) (oppositeRegular L) p sizeB sizeM sizeB
  have w : planeMap 5 ((twistFor true).axis.f p)=KSPatch.onBase true (planeMap 5 p) :=
    KSTurning.atBase _ _ _ _
  rw [w] at g
  obtain ⟨a,t,c,u,e⟩ := g
  fin_cases s
  · exact c false
  · exact c true
  · exact u false ((KSIncidence.west true _ false).mpr h)
  · exact t false ((KSIncidence.east true _ false).mpr h)
  · exact t true ((KSIncidence.east true _ true).mpr h)
  · exact u true ((KSIncidence.west true _ true).mpr h)
  · exact e ((KSIncidence.first true _).mpr h)
  exact a ((KSIncidence.last true _).mpr h)

end
end KSMaterial