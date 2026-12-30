import KSFullComponentEdges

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

/-- The local criterion uses the image of the indicated component morphism
under the derived fibre functor, and the global criterion uses its nonvanishing. -/
def hit (localTest : Bool) (k : Fin 6) {A B : Ambient} (f : ShiftedHom A B 1) :=
  if localTest then ∃ p, seen k p f else f≠0

inductive Marked (X : Arrows (family false)) (Y : Arrows (family true)) (localTest : Bool) :
    ∀ p q : Node, actual p → actual q → Prop
  | along (e : Edge) (j : Vertex) (i : Position false (src e))
      (l : Position false (dst e)) (r : Position true j)
      (check : hit localTest 4 (east X e i l)) :
      Marked X Y localTest (src e,j) (dst e,j) (index _ (i,r)) (index _ (l,r))
  | reverse (e : Edge) (j : Vertex) (i : Position true (dst e))
      (l : Position true (src e)) (r : Position false j)
      (check : hit localTest 5 (west Y e i l)) :
      Marked X Y localTest (j,dst e) (j,src e) (index _ (r,i)) (index _ (r,l))

theorem globalHit {k : Fin 6} {A B : Ambient} {f : ShiftedHom A B 1}
    (h : hit true k f) : hit false k f := by
  have q : ∃ p, seen k p f := h
  obtain ⟨p,v⟩ := q
  exact KSMoved.actual f k p v

theorem global {p q : Node} {u : actual p} {v : actual q} (a : Marked X Y true p q u v) :
    Marked X Y false p q u v := by
  cases a with
  | along e j i l r c => exact .along e j i l r (globalHit c)
  | reverse e j i l r c => exact .reverse e j i l r (globalHit c)

end
end KSComponent