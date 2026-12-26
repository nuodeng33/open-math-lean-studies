import BRawOctMove

/-! Translation carries both ordered operands of the degree 12 product. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]

structure Dodec (K : Type) where
  old : Oct K
  x : Three K
  y : Two K

namespace Dodec

def L (t : Dodec K) := t.old.V + third t.old.g t.x
def R (t : Dodec K) := quartic t.old.g + second t.y
def V (t : Dodec K) := t.L*t.R
def frame (t : Dodec K) := join t.old.frame t.V

lemma lPivot (t : Dodec K) : Pivot t.L 8 :=
  t.old.pivot.adjust (basis_three t.old.g) (by decide) _
lemma rPivot (t : Dodec K) : Pivot t.R 4 :=
  (pivot_quartic _).adjust basis_two (by decide) _
lemma pivot (t : Dodec K) : Pivot t.V 12 := t.lPivot.mul t.rPivot
lemma basis (t : Dodec K) : Basis t.frame 12 :=
  t.old.basis.next t.pivot (by decide)

structure Move (h : K) (t t' : Dodec K) : Prop where
  prev : Oct.Move h t.old t'.old
  left : shift h t.L = t'.L
  right : shift h t.R = t'.R

variable {h : K} {t u v : Dodec K}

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
  have a := (basis_three v.old.g).injective (add_left_cancel l)
  have b := basis_two.injective (add_left_cancel r)
  cases u; cases v
  exact (Dodec.mk.injEq ..).mpr ⟨g,a,b⟩

omit [Nontrivial K] in
lemma Move.step (m : Move h t u) : Step h u.old.frame t.V u.V :=
  pivot_step m.left m.right (adds ..) (join_range (adds ..))

omit [Nontrivial K] in
lemma Move.carries (m : Move h t u) : Carries h t.frame u.frame :=
  m.prev.carries.next m.step

omit [Nontrivial K] in
theorem moves (h : K) (t : Dodec K) : ∃ u, Move h t u := by
  let o := Oct.slide h t.old
  have mo : Oct.Move h t.old o := Oct.moves ..
  obtain ⟨x,hx⟩ := mo.third.operand mo.oct t.x
  obtain ⟨y,hy⟩ := (second_move h).operand mo.quartic t.y
  exact ⟨⟨o,x,y⟩,mo,hx,hy⟩

end Dodec

end
end MultiplicationBudget.BRawRing
