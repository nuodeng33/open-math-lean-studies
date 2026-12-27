module

public import RankCompetition.NR01.TransferNineKernel

/-! For a generic five-dimensional slice with at least
twenty-five vertices all nine labels are facets. At
most two of the thirty-six pairs can be missing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector}

lemma parity_identity {j : ℕ} (hj : j ≤ 5) :
    2 + 6 * contribution 5 1 j =
      2 * contribution 5 2 j + 12 * contribution 5 0 j := by
  interval_cases j <;> decide

lemma pairs_any (H : Finset Label)
    (hh : ∀ S ∈ faces W b 2, S ⊆ H) : num W b 2 ≤ H.card.choose 2 := by
  have hs : faces W b 2 ⊆ H.powersetCard 2 := fun S hS =>
    mem_powersetCard.mpr ⟨hh S hS,(mem_faces.mp hS).1⟩
  exact (card_le_card hs).trans_eq (card_powersetCard _ _)

lemma limited (hg : Generic W b) (hr : NoRay W) (hd : finrank ℝ W = 5)
    (hc : 25 ≤ Fintype.card (Points W b)) :
    num W b 1 = 9 ∧ 34 ≤ num W b 2 ∧
    (Fintype.card (Points W b) = 26 ∨ Fintype.card (Points W b) = 28 ∨
      Fintype.card (Points W b) = 30) := by
  obtain ⟨j,hj,hh⟩ := hg.counts hr hd
  have he : ∑ x, (2 + 6 * contribution 5 1 (j x)) =
      ∑ x, (2 * contribution 5 2 (j x) + 12 * contribution 5 0 (j x)) :=
    sum_congr rfl fun x _ => parity_identity (hj x)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,sum_add_distrib,
    ← mul_sum,← mul_sum,← hh 1 (by decide),← hh 2 (by decide),← hh 0 (by decide)] at he
  have h₀ := num_le W b 0
  rw [Nat.choose_zero_right] at h₀
  have h₁ := num_le W b 1
  have h₂ := num_le W b 2
  rw [Fintype.card_fin,Nat.choose_one_right] at h₁
  rw [Fintype.card_fin,show Nat.choose 9 2 = 36 by decide] at h₂
  let S := univ.filter (fun i : Label => ∃ x : Points W b, i ∈ active x.val)
  have ha : S.card ≤ num W b 1 := by
    have hs : S.image (fun i => ({i}:Finset Label)) ⊆ faces W b 1 := by
      intro T ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
      exact mem_faces.mpr ⟨card_singleton _,x,singleton_subset_iff.mpr hx⟩
    have hi : Function.Injective (fun i => ({i}:Finset Label)) := fun _ _ h => singleton_injective h
    exact (card_image_of_injective S hi).symm.le.trans (card_le_card hs)
  have hb := pairs_any S (W := W) (b := b) (by
    intro T ht i hi
    obtain ⟨x,hx⟩ := (mem_faces.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,x,hx hi⟩)
  have hu : num W b 1 = 9 := by
    have hm : num W b 2 ≤ (num W b 1).choose 2 := hb.trans (Nat.choose_le_choose _ ha)
    generalize num W b 1 = m at *
    by_contra hn
    have hu : m ≤ 8 := by omega
    have hf : 2*m.choose 2 ≤ 7*m := by interval_cases m <;> decide
    omega
  exact ⟨hu,by omega,by omega⟩

lemma escape (h : 34 ≤ num W b 2) (i : Label) (E : Finset Label)
    (hi : i ∉ E) (he : E.card = 3) :
    ∃ a ∈ E, ∃ x : Points W b, {i,a} ⊆ active x.val := by
  by_contra! hn
  let S := E.image (fun a => ({i,a}:Finset Label))
  have hinj : Set.InjOn (fun a => ({i,a}:Finset Label)) (↑E : Set Label) := by
    intro a ha c _ e
    change ({i,a}:Finset Label) = {i,c} at e
    have h₁ : a ∈ ({i,c}:Finset Label) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp h₁).resolve_left (fun h => hi (h ▸ ha)))
  have hs : S.card = 3 := (card_image_of_injOn hinj).trans he
  have hd : Disjoint S (faces W b 2) := by
    refine disjoint_left.mpr fun A ha hb => ?_
    obtain ⟨a,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx⟩ := (mem_faces.mp hb).2
    exact hn a ht x hx
  have hh : S ∪ faces W b 2 ⊆ univ.powersetCard 2 := by
    intro A hA
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rcases mem_union.mp hA with hA|hA
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
      exact card_pair (fun e => hi (e.symm ▸ ha))
    exact (mem_faces.mp hA).1
  have hz := card_le_card hh
  rw [card_union_of_disjoint hd,hs,card_powersetCard,card_univ,Fintype.card_fin,
    show Nat.choose 9 2 = 36 by decide] at hz
  unfold num at h
  omega

end RankCompetition.NR01.Odd.Nine
