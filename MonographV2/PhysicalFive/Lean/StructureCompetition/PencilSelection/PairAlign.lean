module

public import StructureCompetition.PencilSelection.AlignedStrip

/-!
# The first center fixes the lower factor and the quartic center

PAIR-OBSTRUCTION.md §1. For a twelve or sixteen peak recover
the same shift from row 23 of the higher output and row 19 of
the lower output, including the repeated-product and serial cases.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {A : SixPair V} {p q : ℝ[X]} {τ : ℝ}

theorem SixPair.old_aligned (A : SixPair V) : V ≤ alignedRows 5 A.prefixData.slope :=
  aligned_lower A.prefixData.bound (by decide)

theorem SixPair.serial_rows (hs : A.serial) (ht : A.prefixData.T.height ≠ 10) :
    A.sixth ∈ alignedRows 6 A.prefixData.slope ∧
    A.output ≤ augment (alignedRows 5 A.prefixData.slope) A.sixth := by
  have h₁ : A.fifth ∈ alignedRows 5 A.prefixData.slope :=
    A.prefixData.aligned_twenty ht A.a A.b hs.1
  have h₂ := augment_le A.old_aligned h₁
  refine ⟨?_,pair_span_le (A.old_aligned.trans le_sup_left) (old_mem h₁) (new_mem _ _)⟩
  have he := A.prefixData.second_aligned hs.2.2.1
  rcases hs.2.2.2 with h|h
  · exact aligned_mul (i := 5) (j := 1) (by decide) (by decide) (h₂ A.c) (he h.2.2)
  exact aligned_mul (i := 1) (j := 5) (by decide) (by decide) (he h.2.2) (h₂ A.d)

theorem SixPair.two_rows (A : SixPair V) (ht : A.prefixData.T.height ≠ 10) :
    ∃ t : ℝ[X], t ∈ alignedRows 6 A.prefixData.slope ∧ t.natDegree = 24 ∧
      A.output ≤ augment (alignedRows 5 A.prefixData.slope) t := by
  rcases A.dependence with hd|hs
  · let S := A.prefixData
    have hi : S.T.height ≠ 10 := ht
    rcases S.pattern.2.2.2.1 with h|h|h
    · exact (hi h).elim
    · have hh : S.H.height = 8 := A.third_eight h
      have he := S.fourth_twelve hh h
      have hl : S.T.gen.natDegree = 12 := h
      have hn : S.T.gen ≠ 0 := by intro e; simp [e] at hl
      refine ⟨S.T.gen*S.T.gen,aligned_mul (i := 3) (j := 3) (by decide) (by decide)
        (he S.T.self) (he S.T.self),?_,pair_span_le (A.old_aligned.trans le_sup_left)
          (S.square_twelve hh h A.a A.b) (S.square_twelve hh h hd.1 hd.2)⟩
      rw [natDegree_mul hn hn,hl]
    have hh := S.pattern.2.2.2.2 h
    have hl : S.T.gen.natDegree = 16 := h
    have hk : S.H.gen.natDegree = 8 := hh
    have hn : S.T.gen ≠ 0 := by intro e; simp [e] at hl
    have hm : S.H.gen ≠ 0 := by intro e; simp [e] at hk
    refine ⟨S.T.gen*S.H.gen,aligned_mul (i := 4) (j := 2) (by decide) (by decide)
      (S.fourth_sixteen h S.T.self) (S.third_aligned hh S.H.self),?_,
      pair_span_le (A.old_aligned.trans le_sup_left)
      (S.sixteen_output h A.a A.b A.high.1 A.cap5)
      (S.sixteen_output h hd.1 hd.2 A.high.2.1 A.cap6)⟩
    rw [natDegree_mul hn hm,hl,hk]
  obtain ⟨hx,hy⟩ := A.serial_rows hs ht
  exact ⟨_,hx,hs.2.1,hy⟩

theorem SixPair.center (A : SixPair V) (ht : A.prefixData.T.height ≠ 10)
    (hp : p ∈ A.output) (hq : q ∈ A.output)
    (hs : StandardPair p q) (hc : p.coeff 23 = 0) :
    A.prefixData.slope = 0 ∧ q.coeff 19 = 0 := by
  obtain ⟨t,hv,hd,he⟩ := A.two_rows ht
  have hf := augment_le (aligned_mono (i := 5) (j := 6) (by decide)) hv
  have h₁ := (aligned_iff.mp (hf (he hp))).2
  have h₂ := (high_augment (aligned_bound 5 A.prefixData.slope)
    (show 4*5 < t.natDegree by omega) (he hq)).resolve_right (by have := hs.deg2; omega)
  have h₃ := (aligned_iff.mp h₂).2
  have h₄ : p.coeff 24 = 1 := hs.deg1 ▸ hs.first.coeff_natDegree
  change p.coeff 23 = ((6:ℕ):ℝ)*A.prefixData.slope*p.coeff 24 at h₁
  rw [hc,h₄] at h₁
  have hx : A.prefixData.slope = 0 := by push_cast at h₁;linarith
  refine ⟨hx,?_⟩
  rw [hx,mul_zero,zero_mul] at h₃
  exact h₃

end
end StructureCompetition.PencilSelection
