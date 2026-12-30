import KSFullActiveEdgesLeft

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

theorem readRight {U : Objects Row} (x : Input U)
    (h : KSMoved.singleAt (twistFor true) 5 4 (diagram x))
    (p : V) (e : Edge)
    (z : planeMap 5 p ∈ levelSet (vertex true (activeIndex e))) :
    seen 5 p (KSJet.represented (vertical (signedInput x true) e)) := by
  have w : planeMap 5 ((twistFor true).axis.f p)=KSPatch.onBase true (planeMap 5 p) :=
    KSTurning.atBase _ _ _ _
  obtain ⟨a,b,c,d⟩ := h
  have s (i : Bool) (r : planeMap 5 p ∈ levelSet (vertex true 7)) :=
    a p i (by rw [w];exact (KSIncidence.last true _).mpr r)
  have t (a i : Bool) (r : planeMap 5 p ∈ levelSet (vertex true (if i then 4 else 3))) :=
    b p a i (by rw [w];exact (KSIncidence.east true _ i).mpr r)
  have u (a i : Bool) (r : planeMap 5 p ∈ levelSet (vertex true (if i then 5 else 2))) :=
    c p a i (by rw [w];exact (KSIncidence.west true _ i).mpr r)
  have v (i : Bool) (r : planeMap 5 p ∈ levelSet (vertex true 6)) :=
    d p i (by rw [w];exact (KSIncidence.first true _).mpr r)
  fin_cases e
  · exact v false z
  · exact KSStrongProduct.negated _ (v true z)
  · exact u false false z
  · exact u true false z
  · exact u false true z
  · exact u true true z
  · exact t false false z
  · exact t false true z
  · exact KSStrongProduct.negated _ (t true false z)
  · exact KSStrongProduct.negated _ (t true true z)
  · exact s false z
  · exact KSStrongProduct.negated _ (s true z)

end
end KSActiveEdges