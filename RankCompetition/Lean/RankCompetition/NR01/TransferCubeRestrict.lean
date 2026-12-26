module

public import RankCompetition.NR01.TransferCubeSides

/-! Restriction to the larger half preserves every distinction
between surviving sides. The coefficients of a difference may
have either sign. Nonnegativity on the points forces a nesting
in one of the two directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts.Cube

variable {I V : Type*} [Fintype I] {F : V → I → ℝ} {W : Finset V}
  {i j k l t : I}

lemma Large.restrict (h : Large F W) (hi : live F W t)
    (hs : W.card ≤ 2*(emptyAt F W t).card) :
    Large F (emptyAt F W t) ∧ 2^dim F W < 8*(emptyAt F W t).card := by
  have hd := Nat.pow_le_pow_right (by decide : 0 < 2) hi.less
  rw [pow_succ] at hd
  have hc := h.count
  exact ⟨⟨fun _ hx => h.nn _ (mem_filter.mp hx).1,fun _ hx => h.nz _ (mem_filter.mp hx).1,
    h.split.sub (filter_subset _ _),by omega⟩,by omega⟩

omit [Fintype I] in
lemma Edge.choose (e : Edge F W i j) :
    (W.card ≤ 2*(emptyAt F W i).card) ∨ (W.card ≤ 2*(emptyAt F W j).card) := by
  have ht : W ⊆ emptyAt F W i ∪ emptyAt F W j := by
    intro x hx
    rcases e.apart x hx with hz|hz
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hz⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hz⟩)
  have hc := (card_le_card ht).trans (card_union_le _ _)
  omega

lemma Large.lift (h : Large F W) (ht : live F W t)
    (h₀ : Large F (emptyAt F W t)) (hw : 2^dim F W < 8*(emptyAt F W t).card)
    (e : Edge F W i j) (e' : Edge F W k l)
    (ei : Edge F (emptyAt F W t) i j) (ek : live F (emptyAt F W t) k)
    (he : hit F (emptyAt F W t) i = hit F (emptyAt F W t) k) :
    hit F W i = hit F W k := by
  have hu : hit F (emptyAt F W t) j ⊆ emptyAt F (emptyAt F W t) k := by
    intro x hx
    have hx' := (mem_hit.mp hx).1
    exact mem_filter.mpr ⟨hx',by_contra fun hne =>
      disjoint_left.mp ei.disjoint (he.symm ▸ (mem_hit.mpr ⟨hx',hne⟩)) hx⟩
  obtain ⟨c,hc,hc'⟩ := h₀.ratio ei ek hu
  let g : Module.Dual ℝ (I → ℝ) := LinearMap.proj k - c • LinearMap.proj i
  have hg (x) : g (F x) = F x k - c * F x i := rfl
  obtain ⟨s,hs⟩ := h.pin ht (Subset.refl _) hw g
    (fun x hx => by rw [hg,hc' x hx,sub_self])
  rcases le_total 0 s with hp|hp
  · apply h.nested e' e.first
    intro x hx
    obtain ⟨hx,hi⟩ := mem_hit.mp hx
    have he := hs x hx
    rw [hg] at he
    have ht := mul_nonneg hp (h.nn _ hx t)
    have hv := mul_pos hc ((h.nn x hx i).lt_of_ne hi.symm)
    exact mem_hit.mpr ⟨hx,(show 0 < F x k by linarith).ne'⟩
  symm
  apply h.nested e e'.first
  intro x hx
  obtain ⟨hx,hk⟩ := mem_hit.mp hx
  have he := hs x hx
  rw [hg] at he
  have ht := mul_nonpos_of_nonpos_of_nonneg hp (h.nn _ hx t)
  have hv := (h.nn x hx k).lt_of_ne hk.symm
  apply mem_hit.mpr
  refine ⟨hx,fun hi => ?_⟩
  rw [hi,mul_zero] at he
  linarith

end RankCompetition.NR01.Transfer.SpanCuts.Cube
