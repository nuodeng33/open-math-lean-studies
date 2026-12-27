module

public import RankCompetition.NR01.GaleTenStable
public import RankCompetition.NR01.ShadowSideOrder

/-!
# Polygon side information at a represented vertex
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

def nextTo (a b : Fin n) : Prop := b = a+1 ∨ a = b+1

variable {a b e : Fin n}

include C in
theorem side_ends (h : nextTo a b) :
    ∃ e : Fin n, slack n e a = 0 ∧ slack n e b = 0 ∧ a ≠ b ∧
      ∀ t, slack n e t = 0 → t = a ∨ t = b := by
  rcases h with rfl|rfl
  · exact ⟨a,(Cubic.zero_at C.three).mpr (.inl rfl),(Cubic.zero_at C.three).mpr (.inr rfl),
      (Cubic.cyclic_step C.three a).1,fun _ ht => (Cubic.zero_at C.three).mp ht⟩
  exact ⟨b,(Cubic.zero_at C.three).mpr (.inr rfl),(Cubic.zero_at C.three).mpr (.inl rfl),
    (Cubic.cyclic_step C.three b).1.symm,fun _ ht => Or.symm ((Cubic.zero_at C.three).mp ht)⟩

theorem old_slack (hx : x ∈ C.marked) (e : Fin n) :
    C.p.image (C.old x) e.rev = slack n e (C.tag x) := by
  rw [C.old_image hx,column,← rev_entry,Fin.rev_rev]

theorem row_sub (hx : x ∈ C.marked) (hs : C.Stable x)
    (he : slack n e (C.tag x) = 0) : C.p.rowLabels e ⊆ active x.val := by
  intro k hk
  rw [Pair.rowLabels,mem_filter] at hk
  rw [← C.old_slack hx] at he
  rw [← hs,mem_active]
  exact (mul_eq_zero.mp (C.p.image_vanish (C.old_nn x) he k)).resolve_left hk.2

theorem row_zero (hx : x ∈ C.marked) (hs : C.p.rowLabels e ⊆ active x.val) :
    slack n e (C.tag x) = 0 := by
  rw [← C.old_slack hx,C.p.image_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : C.p.U e.rev k = 0
  · rw [h,zero_mul]
  rw [C.old_zero (hs (mem_filter.mpr ⟨mem_univ _,h⟩)),mul_zero]

theorem linked_inter (hxy : x ≠ y) (hc : 4 ≤ (active x.val ∩ active y.val).card) :
    Linked x y := by
  have hh : active x.val \ active y.val ≠ ∅ := by
    intro he
    have hsub := sdiff_eq_empty_iff_subset.mp he
    exact hxy (active_injective _ _ (eq_of_subset_of_card_le hsub (by rw [C.five,C.five])))
  have he : (active x.val \ active y.val).card = 1 := by
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hh)
    have hu := card_sdiff_add_card_inter (active x.val) (active y.val)
    rw [C.five] at hu
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp (hi.symm ▸ mem_singleton_self i :
    i ∈ active x.val \ active y.val)
  refine ⟨i,hi₁,hi₂,?_⟩
  intro j hj hne
  by_contra h
  have hk := mem_sdiff.mpr ⟨hj,h⟩
  rw [hi,mem_singleton] at hk
  exact hne hk

theorem side_edge {z : C.Pt} {S : Face}
    (hx : x ∈ C.marked) (hy : y ∈ C.marked) (hz : z ∈ C.marked)
    (hs : C.Stable x) (ht : C.Stable y)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (hc : S.card = 3) (h₁ : S ⊆ active x.val) (h₂ : S ⊆ active y.val)
    (h₃ : S ⊆ active z.val) (hab : nextTo (C.tag x) (C.tag y)) :
    Linked x y := by
  obtain ⟨e,he,hf,hne,ends⟩ := C.side_ends hab
  apply C.linked_inter (fun h => hne (congrArg C.tag h))
  by_contra! h
  have heq := eq_of_subset_of_card_le (subset_inter h₁ h₂) (by omega)
  have hw : C.p.rowLabels e ⊆ S := by
    rw [heq]
    exact subset_inter (C.row_sub hx hs he) (C.row_sub hy ht hf)
  exact (ends _ (C.row_zero hz (hw.trans h₃))).elim
    (fun h => hzx (C.tag_inj hz hx h)) (fun h => hzy (C.tag_inj hz hy h))

end Scene

end RankCompetition.NR01.Odd.Ten
