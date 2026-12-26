import BRawOctic

/-! An ordered pair is transported uniquely, independent of any genericity hypothesis. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]

omit [Nontrivial K] in
lemma adds {D : Type} [AddCommGroup D] [Module K D] (A : D →ₗ[K] K[X]) (p : K[X]) (x : D) :
    p+A x ∈ LinearMap.range (join A p) :=
  (LinearMap.range _).add_mem (join_self ..) (join_range (LinearMap.mem_range_self A x))

namespace Oct

variable {h : K} {o u v : Oct K}

lemma Move.back (m : Move h o u) : Move (-h) u o := by
  refine ⟨by rw [m.base]; ring,?_,?_⟩
  · rw [← m.left,shift_back h o.lPivot.origin]
  rw [← m.right,shift_back h o.rPivot.origin]

lemma Move.unique (m : Move h o u) (n : Move h o v) : u = v := by
  have g := m.base.trans n.base.symm
  have l := m.left.symm.trans n.left
  have r := m.right.symm.trans n.right
  rw [L,L,g] at l
  rw [R,R,g] at r
  have a := basis_two.injective (add_left_cancel l)
  have b := basis_two.injective (add_left_cancel r)
  cases u;cases v
  simp only [Prod.mk.injEq] at a b
  exact (Oct.mk.injEq ..).mpr ⟨g,b.2,a.1,b.1⟩

omit [Nontrivial K] in
lemma Move.quartic (m : Move h o u) :
    Step h second (BRawRing.quartic o.g) (BRawRing.quartic u.g) := by
  rw [m.base]
  exact quartic_move ..

omit [Nontrivial K] in
lemma Move.third (m : Move h o u) : Carries h (third o.g) (third u.g) :=
  (second_move h).next m.quartic

omit [Nontrivial K] in
lemma Move.oct (m : Move h o u) : Step h (BRawRing.third u.g) o.V u.V :=
  pivot_step m.left m.right (adds ..) (adds ..)

omit [Nontrivial K] in
lemma Move.carries (m : Move h o u) : Carries h o.frame u.frame :=
  m.third.next m.oct

end Oct

end
end MultiplicationBudget.BRawRing
