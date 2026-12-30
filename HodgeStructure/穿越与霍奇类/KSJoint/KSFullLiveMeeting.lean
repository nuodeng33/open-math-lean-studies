import KSFullLiveSides

namespace KSLive
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag NineTable

def apex (e : Edge) : Vertex := if e.val < 6 then 6 else 7

theorem front (b : Bool) (r : KSGrid.All (KSTag.extra b)) (x : KSPatch.D)
    (h : x ∈ region b 6 (KSTag.read b 6 r)) :
    x ∈ KSPatch.firstSheet b 4 ∩ KSPatch.secondSheet b 4 := by
  have a : x ∈ region b 2 (KSTag.read b 2 r) := toFirst b false r h
  have c : x ∈ region b 5 (KSTag.read b 5 r) := toSecond b false r h
  change x ∈ Atlas.levelSet (vertex b 2) ∩ Atlas.levelSet (vertex b 5)
  rw [setUnion,setUnion]
  exact ⟨Set.mem_iUnion.mpr ⟨_,a⟩,Set.mem_iUnion.mpr ⟨_,c⟩⟩

theorem back (b : Bool) (r : KSGrid.All (KSTag.extra b)) (x : KSPatch.D)
    (h : x ∈ region b 7 (KSTag.read b 7 r)) :
    x ∈ KSPatch.firstSheet b 5 ∩ KSPatch.secondSheet b 5 := by
  have a : x ∈ region b 3 (KSTag.read b 3 r) := toFirst b true r h
  have c : x ∈ region b 4 (KSTag.read b 4 r) := toSecond b true r h
  change x ∈ Atlas.levelSet (vertex b 3) ∩ Atlas.levelSet (vertex b 4)
  rw [setUnion,setUnion]
  exact ⟨Set.mem_iUnion.mpr ⟨_,a⟩,Set.mem_iUnion.mpr ⟨_,c⟩⟩

theorem nested (b : Bool) (e : Edge) :
    shrinks b (apex e) (src e) ∧ shrinks b (apex e) (dst e) := by
  have a : shrinks b 6 2 := toFirst b false
  have c : shrinks b 6 5 := toSecond b false
  have d : shrinks b 7 3 := toFirst b true
  have t : shrinks b 7 4 := toSecond b true
  have f (i : Vertex) : shrinks b i 0 := fun r _ _ => baseSide b false r _
  have g (i : Vertex) : shrinks b i 1 := fun r _ _ => baseSide b false r _
  have h (i : Vertex) : shrinks b i i := fun _ => Set.Subset.rfl
  fin_cases e
  · exact ⟨h 6,a⟩
  · exact ⟨h 6,c⟩
  · exact ⟨a,f 6⟩
  · exact ⟨a,g 6⟩
  · exact ⟨c,f 6⟩
  · exact ⟨c,g 6⟩
  · exact ⟨f 7,d⟩
  · exact ⟨f 7,t⟩
  · exact ⟨g 7,d⟩
  · exact ⟨g 7,t⟩
  · exact ⟨d,h 7⟩
  exact ⟨t,h 7⟩

def center (b : Bool) (e : Edge) (r : KSGrid.All (KSTag.extra b)) :=
  reference b (apex e) (KSTag.read b (apex e) r)

theorem choices (b : Bool) (e : Edge) (r : KSGrid.All (KSTag.extra b)) :
    center b e r ∈ region b (src e) (KSTag.read b (src e) r) ∩
      region b (dst e) (KSTag.read b (dst e) r) := by
  have h : center b e r ∈ region b (apex e) (KSTag.read b (apex e) r) := exactView _ _ _
  exact ⟨(nested b e).1 r h,(nested b e).2 r h⟩

end
end KSLive