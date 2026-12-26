module

public import RankCompetition.NR01.ShadowUnseen

/-!
# Transferring a star across a generic translation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {c : Fin r → ℝ} {e : Fin n ↪ Points W b} {i : Fin n}

theorem regular_of_mem (hi : i ∉ irregular e) : BasisSet W (active (e i).val) := by
  by_contra h
  exact hi (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

def losses (g : Points W b ↪ Points W c) (e : Fin n ↪ Points W b) (R : Finset (Fin n)) :=
  univ.filter fun i => g (e i) ∈ (unseen c e R).biUnion neighbors

theorem losses_count (hc : Generic W c) (hW : NoRay W) (hd : finrank ℝ W = d)
    (g : Points W b ↪ Points W c) (e : Fin n ↪ Points W b) (R : Finset (Fin n)) :
    (losses g e R).card ≤ d * (unseen c e R).card := by
  let B := (unseen c e R).biUnion neighbors
  have hsub : (losses g e R).image (g ∘ e) ⊆ B := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  have hB := (card_le_card hsub).trans (show B.card ≤ _ from card_biUnion_le)
  rw [card_image_of_injective _ (g.injective.comp e.injective)] at hB
  have hh := sum_le_sum (s := unseen c e R)
    (fun x _ => (neighbors_card (fun z => hc.basis z.property) hW x).le)
  rw [sum_const,smul_eq_mul,hd,mul_comm] at hh
  exact hB.trans hh

theorem pivot_through (hc : Generic W c) (hW : NoRay W)
    {g : Points W b ↪ Points W c} (hg : ∀ v, active (g v).val ⊆ active v.val)
    {R : Finset (Fin n)} (h : i ∉ losses g e R) (hi : i ∉ irregular e)
    (s : Fin r) (hs : s ∈ active (e i).val) :
    ∃ j ∈ R, s ∉ active (e j).val ∧ (active (e i).val).erase s ⊆ active (e j).val := by
  have hx := regular_of_mem hi
  have eq : active (g (e i)).val = active (e i).val :=
    eq_of_subset_of_card_le (hg _) (by rw [hx.card,(hc.basis (g (e i)).property).card])
  obtain ⟨D,hD⟩ := hc.directions
  have hs' : s ∈ active (g (e i)).val := by rw [eq];exact hs
  obtain ⟨w,_,_,_,hw,hk,_⟩ := hD.pivot hW (g (e i)) hs'
  have hl : Linked (g (e i)) w := ⟨s,hs',hw,hk⟩
  have hl' := hl.reverse ((hc.basis (g (e i)).property).card.trans (hc.basis w.property).card.symm)
  have hv : w ∉ unseen c e R := fun hz => h (mem_filter.mpr
    ⟨mem_univ _,mem_biUnion.mpr ⟨w,hz,mem_neighbors.mpr hl'⟩⟩)
  obtain ⟨j,hj,hsub⟩ := seen hv
  have keep : (active (e i).val).erase s ⊆ active (e j).val := by
    rw [← eq]
    exact fun _ h => hsub (hk _ (mem_erase.mp h).2 (mem_erase.mp h).1)
  refine ⟨j,hj,?_,keep⟩
  intro hj'
  have he : e i = e j := by
    apply Subtype.ext
    apply (e i).property.unique (e j).property.1.1
    intro k ha
    by_cases hks : k=s
    · exact hks.symm ▸ hj'
    exact keep (mem_erase.mpr ⟨hks,ha⟩)
  rw [← he,← eq] at hsub
  have hwa := eq_of_subset_of_card_le hsub
    ((hc.basis (g (e i)).property).card.trans (hc.basis w.property).card.symm).le
  exact hw (hwa.symm ▸ hs')

end RankCompetition.NR01.Odd.Cubic
