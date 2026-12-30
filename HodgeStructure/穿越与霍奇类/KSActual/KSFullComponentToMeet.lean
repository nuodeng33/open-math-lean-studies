import KSFullComponentFromMeet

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
open KSTag (actual index Selection)
open KSGrid (Node)
open KSOuter.Atlas (Base Eight)
open KSTag (lhs rhs)
open KSPresent (fullLeft fullRight)
variable {X : Arrows (family false)} {Y : Arrows (family true)}

variable (a : fullLeft X) (b : fullRight Y)
include a b

theorem meet {p q : Node} {u : actual p} {v : actual q} (m : Marked X Y true p q u v) :
    KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  cases m with
  | along e j i l r c =>
    obtain ⟨p,t⟩ := (show ∃ p, seen 4 p (east X e i l) from c)
    obtain ⟨w,h⟩ := (alongLeft a e i l p).mp t
    have s : KSTag.reference true j r ∈ region true j r := KSTag.exactView _ _ _
    exact ⟨.left e j,Sum.elim (planeMap 4 p) (KSTag.reference true j r),⟨w,s⟩,h,s⟩
  | reverse e j i l r c =>
    obtain ⟨p,t⟩ := (show ∃ p, seen 5 p (west Y e i l) from c)
    obtain ⟨w,h⟩ := (alongRight b e i l p).mp t
    have s : KSTag.reference false j r ∈ region false j r := KSTag.exactView _ _ _
    exact ⟨.right e j,Sum.elim (KSTag.reference false j r) (planeMap 5 p),⟨s,w⟩,s,h⟩

theorem equivalent (p q : Node) (u : actual p) (v : actual q) :
    Marked X Y true p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty :=
  ⟨meet a b,fun c => reach a b c.1 c.2⟩

omit a b in
def closedUnder (X : Arrows (family false)) (Y : Arrows (family true))
    (l : Bool) (f : Selection) :=
  ∀ p q u v, Marked X Y l p q u v → f p u = true → f q v = true

theorem negative (l : Bool) (f : Selection) (h : KSTag.proper f) (v : closedUnder X Y l f) :
    KSTag.sum f < 0 := by
  apply KSTag.negative _ h
  intro p q t i j e
  have w := reach a b t e
  apply v
  cases l
  · exact global w
  exact w

end
end KSComponent