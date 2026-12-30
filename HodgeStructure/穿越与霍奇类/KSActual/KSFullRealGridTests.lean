import KSFullPresentPair

namespace KSRealGrid
open CategoryTheory KSOuter KSTag
open scoped Matrix Manifold ContDiff
noncomputable section

open KSProbe (seen)
open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSPresent (fullLeft fullRight)
open KSDeck (planeMap surface)
open NineTable (Edge src dst)
open KSPatch (D onBase)
open KSOuter.Atlas (levelSet Base Eight)
open KSReframe (simple)
open scoped KSProbe KSSite
open KSUntie (family twistFor)
open KSIncidence (activeIndex horizontal vertical first last east west positions)
open KSGrid (Node)

theorem readLeft {X : Arrows (family false)} (h : fullLeft X)
    (e : Edge) (x : D) (p : KSDeck.V) (ε : planeMap 4 p=x) :
    seen 4 p (horizontal X e) ↔ x ∈ levelSet (vertex false (activeIndex e)) := by
  have w : planeMap 4 ((twistFor false).axis.f p)=onBase false x :=
    (KSTurning.atBase false 4 _ p).trans (congrArg (onBase false) ε)
  obtain ⟨a,b,c,d⟩ := h.2.2
  have s (i : Bool) := (a p i).trans (show planeMap 4 ((twistFor false).axis.f p) ∈ surface 4 ↔ x ∈ levelSet (vertex false 6) from
    by rw [w];exact first false x)
  have t (r i : Bool) := (b p r i).trans (show simple 4 i (planeMap 4 ((twistFor false).axis.f p)) ↔ x ∈ levelSet (vertex false (if i then 5 else 2)) from
    by rw [w];exact west false x i)
  have u (r j : Bool) := (c p r j).trans (show simple 5 j (planeMap 4 ((twistFor false).axis.f p)) ↔ x ∈ levelSet (vertex false (if j then 4 else 3)) from
    by rw [w];exact east false x j)
  have v (j : Bool) := (d p j).trans (show planeMap 4 ((twistFor false).axis.f p) ∈ surface 5 ↔ x ∈ levelSet (vertex false 7) from
    by rw [w];exact last false x)
  fin_cases e
  · exact s false
  · exact s true
  · exact t false false
  · exact t true false
  · exact t false true
  · exact t true true
  · exact u false false
  · exact u false true
  · exact u true false
  · exact u true true
  · exact v false
  · exact v true

theorem readRight {Y : Arrows (family true)} (h : fullRight Y)
    (e : Edge) (x : D) (p : KSDeck.V) (ε : planeMap 5 p=x) :
    seen 5 p (vertical Y e) ↔ x ∈ levelSet (vertex true (activeIndex e)) := by
  have w : planeMap 5 ((twistFor true).axis.f p)=onBase true x :=
    (KSTurning.atBase true 5 _ p).trans (congrArg (onBase true) ε)
  obtain ⟨a,b,c,d⟩ := h.2.2
  have s (i : Bool) := (a p i).trans (show planeMap 5 ((twistFor true).axis.f p) ∈ surface 5 ↔ x ∈ levelSet (vertex true 7) from
    by rw [w];exact last true x)
  have t (r i : Bool) := (b p r i).trans (show simple 5 i (planeMap 5 ((twistFor true).axis.f p)) ↔ x ∈ levelSet (vertex true (if i then 4 else 3)) from
    by rw [w];exact east true x i)
  have u (r j : Bool) := (c p r j).trans (show simple 4 j (planeMap 5 ((twistFor true).axis.f p)) ↔ x ∈ levelSet (vertex true (if j then 5 else 2)) from
    by rw [w];exact west true x j)
  have v (j : Bool) := (d p j).trans (show planeMap 5 ((twistFor true).axis.f p) ∈ surface 4 ↔ x ∈ levelSet (vertex true 6) from
    by rw [w];exact first true x)
  fin_cases e
  · exact v false
  · exact v true
  · exact u false false
  · exact u true false
  · exact u false true
  · exact u true true
  · exact t false false
  · exact t false true
  · exact t true false
  · exact t true true
  · exact s false
  · exact s true

end
end KSRealGrid