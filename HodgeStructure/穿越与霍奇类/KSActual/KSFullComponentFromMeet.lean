import KSFullComponentGraph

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

theorem reach {p q : Node} (e : KSGrid.Arrow p q) {u : actual p} {v : actual q}
    (m : (u.val ∩ v.val).Nonempty) : Marked X Y true p q u v := by
  obtain ⟨i,rfl⟩ := KSTag.indexOnto p u
  obtain ⟨j,rfl⟩ := KSTag.indexOnto q v
  obtain ⟨z,h,d⟩ := m
  change z ∈ KSTag.sheet p i at h
  change z ∈ KSTag.sheet q j at d
  cases e with
  | left e l =>
    obtain ⟨r,s⟩ := i
    obtain ⟨t,w⟩ := j
    have g : s=w := KSTag.stampInj _ _ ((Eq.symm h.2).trans d.2)
    subst w
    apply Marked.along
    obtain ⟨p,y⟩ := KSProjection.onto 4 (lhs z)
    have v : planeMap 4 p ∈ region false (src e) r ∩ region false (dst e) t := by
      rw [y]
      exact ⟨h.1,d.1⟩
    exact (show ∃ p, seen 4 p (east X e r t) from ⟨p,(alongLeft a e r t p).mpr v⟩)
  | right e l =>
    obtain ⟨s,r⟩ := i
    obtain ⟨w,t⟩ := j
    have g : s=w := KSTag.stampInj _ _ ((Eq.symm h.1).trans d.1)
    subst w
    apply Marked.reverse
    obtain ⟨p,y⟩ := KSProjection.onto 5 (rhs z)
    have v : planeMap 5 p ∈ region true (dst e) r ∩ region true (src e) t := by
      rw [y]
      exact ⟨h.2,d.2⟩
    exact (show ∃ p, seen 5 p (west Y e r t) from ⟨p,(alongRight b e r t p).mpr v⟩)

end
end KSComponent