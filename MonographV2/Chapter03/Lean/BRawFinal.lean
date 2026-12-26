import BRawTwenty

/-! Translation carries both ordered operands of the degree 32 product. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]

structure Final (K : Type) where
  old : Twenty K
  x : Five K
  y : Four K

namespace Final

def L (t : Final K) := t.old.V + t.old.old.frame t.x
def R (t : Final K) := t.old.old.V + t.old.old.old.frame t.y
def V (t : Final K) := t.L*t.R
def frame (t : Final K) := join t.old.frame t.V

lemma lPivot (t : Final K) : Pivot t.L 20 :=
  t.old.pivot.adjust t.old.old.basis (by decide) _
lemma rPivot (t : Final K) : Pivot t.R 12 :=
  t.old.old.pivot.adjust t.old.old.old.basis (by decide) _
lemma pivot (t : Final K) : Pivot t.V 32 := t.lPivot.mul t.rPivot
lemma basis (t : Final K) : Basis t.frame 32 :=
  t.old.basis.next t.pivot (by decide)

structure Move (h : K) (t t' : Final K) : Prop where
  prev : Twenty.Move h t.old t'.old
  left : shift h t.L = t'.L
  right : shift h t.R = t'.R

variable {h : K} {t u v : Final K}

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
  have b := v.old.old.old.basis.injective (add_left_cancel r)
  cases u; cases v
  exact (Final.mk.injEq ..).mpr ⟨g,a,b⟩

omit [Nontrivial K] in
lemma Move.step (m : Move h t u) : Step h u.old.frame t.V u.V :=
  pivot_step m.left m.right (adds ..) (join_range (adds ..))

omit [Nontrivial K] in
lemma Move.carries (m : Move h t u) : Carries h t.frame u.frame :=
  m.prev.carries.next m.step

omit [Nontrivial K] in
theorem moves (h : K) (t : Final K) : ∃ u, Move h t u := by
  obtain ⟨o,mo⟩ := Twenty.moves h t.old
  obtain ⟨x,hx⟩ := mo.prev.carries.operand mo.step t.x
  obtain ⟨y,hy⟩ := mo.prev.prev.carries.operand mo.prev.step t.y
  exact ⟨⟨o,x,y⟩,mo,hx,hy⟩

end Final

end
end MultiplicationBudget.BRawRing
