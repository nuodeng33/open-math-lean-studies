import KSFullComponentRight

namespace KSComponent
open CategoryTheory CategoryTheory.Limits KSPieces
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTag (Position region)
open KSDeck (V planeMap)
open KSOuter (Vertex)
open KSSegment (Split concentrated part)
open KSConvey (Ambient vertex)
open KSUntie (family twistFor separate)
open KSIncidence (horizontal vertical)
open KSCarrier (Arrows)
open KSProbe (inspect seen)
open NineTable (Edge src dst)
open scoped KSSite KSProbe

open KSIncidence (activeIndex)
open KSOuter.Atlas (levelSet)

def east (X : Arrows (family false)) (e : Edge)
    (i : Position false (src e)) (j : Position false (dst e)) :=
  part (left (src e)).parts (left (dst e)).parts (horizontal X e) i j

def west (Y : Arrows (family true)) (e : Edge)
    (j : Position true (dst e)) (i : Position true (src e)) :=
  part (right (dst e)).parts (right (src e)).parts (vertical Y e) j i

theorem both {x : KSPatch.D} {b : Bool} {e : Edge}
    {i : Position b (src e)} {j : Position b (dst e)}
    (h : x ∈ region b (src e) i) (k : x ∈ region b (dst e) j) :
    x ∈ levelSet (KSOuter.vertex b (activeIndex e)) := by
  by_cases w : e.val < 6
  · rw [activeIndex,ite_eq_left w,KSTag.setUnion]
    exact Set.mem_iUnion.mpr ⟨i,h⟩
  rw [activeIndex,ite_eq_right w,KSTag.setUnion]
  exact Set.mem_iUnion.mpr ⟨j,k⟩

theorem alongLeft {X : Arrows (family false)} (a : KSPresent.fullLeft X)
    (e : Edge) (i : Position false (src e)) (j : Position false (dst e)) (p : V) :
    seen 4 p (east X e i j) ↔ planeMap 4 p ∈ region false (src e) i ∩ region false (dst e) j := by
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun t => KSProbe.source _ _ _ h ((left _).outside p i t),
      Classical.byContradiction fun t => KSProbe.target _ _ _ h ((left _).outside p j t)⟩
  rintro ⟨m,n⟩
  exact (KSSegment.seenIff _ _ (horizontal X e) ((left _).selected p i m)
    ((left _).selected p j n)).mpr ((KSRealGrid.readLeft a e _ p rfl).mpr (both m n))

theorem alongRight {Y : Arrows (family true)} (a : KSPresent.fullRight Y)
    (e : Edge) (j : Position true (dst e)) (i : Position true (src e)) (p : V) :
    seen 5 p (west Y e j i) ↔ planeMap 5 p ∈ region true (dst e) j ∩ region true (src e) i := by
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun t => KSProbe.source _ _ _ h ((right _).outside p j t),
      Classical.byContradiction fun t => KSProbe.target _ _ _ h ((right _).outside p i t)⟩
  rintro ⟨m,n⟩
  exact (KSSegment.seenIff _ _ (vertical Y e) ((right _).selected p j m)
    ((right _).selected p i n)).mpr ((KSRealGrid.readRight a e _ p rfl).mpr (both n m))

end
end KSComponent