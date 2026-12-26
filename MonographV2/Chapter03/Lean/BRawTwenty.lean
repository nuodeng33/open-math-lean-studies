import BRawTwelfth

/-! Translation carries both ordered operands of the degree 20 product. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]

structure Twenty (K : Type) where
  old : Dodec K
  x : Four K
  y : Three K

namespace Twenty

def L (t : Twenty K) := t.old.V + t.old.old.frame t.x
def R (t : Twenty K) := t.old.old.V + third t.old.old.g t.y
def V (t : Twenty K) := t.L*t.R
def frame (t : Twenty K) := join t.old.frame t.V

lemma lPivot (t : Twenty K) : Pivot t.L 12 :=
  t.old.pivot.adjust t.old.old.basis (by decide) _
lemma rPivot (t : Twenty K) : Pivot t.R 8 :=
  t.old.old.pivot.adjust (basis_three t.old.old.g) (by decide) _
lemma pivot (t : Twenty K) : Pivot t.V 20 := t.lPivot.mul t.rPivot
lemma basis (t : Twenty K) : Basis t.frame 20 :=
  t.old.basis.next t.pivot (by decide)

structure Move (h : K) (t t' : Twenty K) : Prop where
  prev : Dodec.Move h t.old t'.old
  left : shift h t.L = t'.L
  right : shift h t.R = t'.R

variable {h : K} {t u v : Twenty K}

lemma Move.back (m : Move h t u) : Move (-h) u t := by
  refine ⟨m.prev.back,?_,?_⟩
  · rw [← m.left,shift_back h t.lPivot.origin]
  rw [← m.right,shift_back h t.rPivot.origin]

lemma Move.unique (m : Move h t u) (n : Move h t v) : u = v := by
  have g := m.prev.unique n.prev
  have l := m.left.symm.trans n.left
  have r := m.right.symm.trans n.right
  rw [L,L,g] at l
  rw [R,R,g] at r
  have a := v.old.old.basis.injective (add_left_cancel l)
  have b := (basis_three v.old.old.g).injective (add_left_cancel r)
  cases u; cases v
  exact (Twenty.mk.injEq ..).mpr ⟨g,a,b⟩

omit [Nontrivial K] in
lemma Move.step (m : Move h t u) : Step h u.old.frame t.V u.V :=
  pivot_step m.left m.right (adds ..) (join_range (adds ..))

omit [Nontrivial K] in
lemma Move.carries (m : Move h t u) : Carries h t.frame u.frame :=
  m.prev.carries.next m.step

omit [Nontrivial K] in
theorem moves (h : K) (t : Twenty K) : ∃ u, Move h t u := by
  obtain ⟨o,mo⟩ := Dodec.moves h t.old
  obtain ⟨x,hx⟩ := mo.prev.carries.operand mo.step t.x
  obtain ⟨y,hy⟩ := mo.prev.third.operand mo.prev.oct t.y
  exact ⟨⟨o,x,y⟩,mo,hx,hy⟩

end Twenty

end
end MultiplicationBudget.BRawRing
