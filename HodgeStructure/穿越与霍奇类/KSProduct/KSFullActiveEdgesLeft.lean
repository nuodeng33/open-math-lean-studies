import KSFullActiveEdgesDiagram

namespace KSActiveEdges
open CategoryTheory KSCocycleRows
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V surface planeMap)
open KSCarrier (Objects Arrows)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSIncidence (activeIndex)
open KSTurning (atBase)
open KSUntie (twistFor)
open KSCrossGrid (signedInput horizontal vertical)
open KSProbe (seen)
open NineTable (Edge)
open KSConvey (Ambient)
open scoped KSSite KSProbe

theorem readLeft {U : Objects Row} (x : Input U)
    (h : KSMoved.singleAt (twistFor false) 4 5 (diagram x))
    (p : V) (e : Edge)
    (z : planeMap 4 p ∈ levelSet (vertex false (activeIndex e))) :
    seen 4 p (KSJet.represented (horizontal (signedInput x false) e)) := by
  have w : planeMap 4 ((twistFor false).axis.f p)=KSPatch.onBase false (planeMap 4 p) :=
    KSTurning.atBase _ _ _ _
  obtain ⟨a,b,c,d⟩ := h
  have s (i : Bool) (r : planeMap 4 p ∈ levelSet (vertex false 6)) :=
    a p i (by rw [w];exact (KSIncidence.first false _).mpr r)
  have t (a i : Bool) (r : planeMap 4 p ∈ levelSet (vertex false (if i then 5 else 2))) :=
    b p a i (by rw [w];exact (KSIncidence.west false _ i).mpr r)
  have u (a i : Bool) (r : planeMap 4 p ∈ levelSet (vertex false (if i then 4 else 3))) :=
    c p a i (by rw [w];exact (KSIncidence.east false _ i).mpr r)
  have v (i : Bool) (r : planeMap 4 p ∈ levelSet (vertex false 7)) :=
    d p i (by rw [w];exact (KSIncidence.last false _).mpr r)
  fin_cases e
  · exact s false z
  · exact KSStrongProduct.negated _ (s true z)
  · exact t false false z
  · exact t true false z
  · exact t false true z
  · exact t true true z
  · exact u false false z
  · exact u false true z
  · exact KSStrongProduct.negated _ (u true false z)
  · exact KSStrongProduct.negated _ (u true true z)
  · exact v false z
  · exact KSStrongProduct.negated _ (v true z)

end
end KSActiveEdges