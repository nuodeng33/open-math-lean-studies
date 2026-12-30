import KSFullLiveMeeting

namespace KSLive
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag NineTable

def check (b : Bool) (e : Edge) (x : KSPatch.D) :=
  if e.val < 6 then
     x ∈ KSPatch.firstSheet b 4 ∩ KSPatch.secondSheet b 4 ∧ KSPatch.ideals b 4 x ∧
     KSPatch.holds b x 4 ∧ initial b x
  else
     x ∈ KSPatch.firstSheet b 5 ∩ KSPatch.secondSheet b 5 ∧ KSPatch.ideals b 5 x ∧
     KSPatch.holds b x 5 ∧ final b x

theorem centreCheck (b : Bool) (e : Edge) (r : KSGrid.All (KSTag.extra b)) :
    check b e (center b e r) := by
  have h : center b e r ∈ region b (apex e) (KSTag.read b (apex e) r) := exactView _ _ _
  rw [check]
  split
  · rename_i k
    rw [apex,ite_eq_left k] at h
    have m := front b r _ h
    obtain ⟨_,a,_,_,_,d,f,_⟩ := KSPatch.all _ _ _ m
    exact ⟨m,a,d,bothFirst b _ (f rfl)⟩
  rename_i k
  rw [apex,ite_eq_right k] at h
  have m := back b r _ h
  obtain ⟨_,a,_,_,_,d,_,f⟩ := KSPatch.all _ _ _ m
  exact ⟨m,a,d,bothLast b _ (f rfl)⟩

inductive LocalEdge : KSGrid.Node → KSGrid.Node → Atlas.Base Atlas.Eight → Prop
  | left (e : Edge) (j : Vertex) (x) (p : check false e (lhs x)) :
      LocalEdge (src e,j) (dst e,j) x
  | right (e : Edge) (i : Vertex) (x) (p : check true e (rhs x)) :
      LocalEdge (i,dst e) (i,src e) x

theorem projects {p q : KSGrid.Node} {x : Atlas.Base Atlas.Eight} (h : LocalEdge p q x) :
    KSGrid.Arrow p q := by
  cases h with
  | left e j => exact .left e j
  | right e i => exact .right e i

theorem along {p q : KSGrid.Node} (h : KSGrid.Arrow p q) (r : KSGrid.Labels) :
    ∃ x ∈ sheet p (KSGrid.tag p r) ∩ sheet q (KSGrid.tag q r), LocalEdge p q x := by
  cases h with
  | left e j =>
    let y := reference true j (KSTag.read true j r.2)
    let x := Sum.elim (center false e r.1) y
    have f := choices false e r.1
    have g : y ∈ region true j (KSTag.read true j r.2) := exactView _ _ _
    exact ⟨x,⟨⟨f.1,g⟩,⟨f.2,g⟩⟩,.left e j x (centreCheck false e r.1)⟩
  | right e i =>
    let y := reference false i (KSTag.read false i r.1)
    let x := Sum.elim y (center true e r.2)
    have f := choices true e r.2
    have g : y ∈ region false i (KSTag.read false i r.1) := exactView _ _ _
    exact ⟨x,⟨⟨g,f.2⟩,⟨g,f.1⟩⟩,.right e i x (centreCheck true e r.2)⟩

end
end KSLive