import GlyphInterval

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
/-- The two columns in the non-trivial eigenspaces and the counts of old
classes of codimensions zero, one and two. -/
structure Profile (I : Type*) where
  plus : I → ℤ
  minus : I → ℤ
  unit : I → ℤ
  divisor : I → ℤ
  point : I → ℤ

def Fits (m k t : I → ℤ) (q : ℤ) (u : Profile I) : Prop :=
  (∀ i, 0 ≤ u.plus i ∧ 0 ≤ u.minus i ∧ 0 ≤ u.unit i ∧
    0 ≤ u.divisor i ∧ 0 ≤ u.point i ∧
    u.plus i - u.minus i = slots m i * t i ∧
    u.plus i + u.minus i + u.unit i + u.divisor i + u.point i = k i) ∧
  (∑ i, (u.plus i + u.minus i + u.divisor i + 2*u.point i)) = q

omit [Fintype I] in
theorem slots_pos {m : I → ℤ} (hm : ∀ i, 1 ≤ m i) (i : I) :
    0 < slots m i := by
  unfold slots
  linarith [hm i]

theorem used {m k t : I → ℤ} {q : ℤ} {u : Profile I}
    (hm : ∀ i, 1 ≤ m i) (h : Fits m k t q u) (i : I) :
    slots m i * |t i| ≤ u.plus i + u.minus i := by
  rw [← abs_of_pos (slots_pos hm i),← abs_mul, ← (h.1 i).2.2.2.2.2.1]
  obtain ⟨ha,hb,_⟩ := h.1 i
  exact abs_le.mpr (by constructor <;> linarith)

theorem costBounds {m k t : I → ℤ} {q : ℤ} {u : Profile I}
    (hm : ∀ i, 1 ≤ m i) (h : Fits m k t q u) :
    (∀ i, slots m i * |t i| ≤ k i) ∧
      cost (slots m) t ≤ q ∧ q ≤ 2*(∑ i, k i) - cost (slots m) t := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨_,_,ha,hb,hc,_,he⟩ := h.1 i
    linarith [used hm h i]
  · rw [← h.2]
    apply sum_le_sum
    intro i _
    obtain ⟨_,_,_,hb,hc,_⟩ := h.1 i
    linarith [used hm h i]
  · unfold cost
    rw [← h.2,mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    obtain ⟨_,_,ha,hb,_,_,he⟩ := h.1 i
    linarith [used hm h i]

end
end FiniteHodge
