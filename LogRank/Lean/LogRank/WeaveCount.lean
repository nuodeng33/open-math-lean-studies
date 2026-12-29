module

public import LogRank.BlockTiltPairs
public import Mathlib.Data.Nat.Choose.Bounds

/-! Count the second subset by its distance from the first subset. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype Z] [DecidableEq Z] {A B : Finset Z}

theorem dist_range {A B : Finset Z} (hB : B.card = m) :
    (B \ A).card ∈ range (min m Aᶜ.card+1) := by
  have hm : (B \ A).card ≤ m := hB ▸ card_le_card sdiff_subset
  have hn : B \ A ⊆ Aᶜ := by intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2
  exact mem_range.mpr (Nat.lt_succ_of_le (le_min hm (card_le_card hn)))

theorem restore {P Q : Finset Z} (hu : P ⊆ A) (hv : Q ⊆ Aᶜ) :
    (P ∪ Q) ∩ A = P ∧ (P ∪ Q) \ A = Q ∧ Disjoint P Q := by
  have hq (z : Z) (hz : z ∈ Q) : z ∉ A := mem_compl.mp (hv hz)
  refine ⟨?_,?_,disjoint_left.mpr fun {x} hx hy => hq x hy (hu hx)⟩
  · ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun z => hq i z h.2),fun h => ⟨Or.inl h,hu h⟩⟩
  ext i
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left (fun z => h.2 (hu z)),fun h => ⟨Or.inr h,hq i h⟩⟩

theorem layer_size (A : Finset Z) (hj : k ≤ m) :
    ((powersetCard m (univ : Finset Z)).filter fun B => (B \ A).card = k).card =
      A.card.choose (m-k) * Aᶜ.card.choose k := by
  rw [← card_powersetCard,← card_powersetCard,← card_product]
  apply card_bij' (fun B _ => (B ∩ A,B \ A)) (fun q _ => q.1 ∪ q.2)
  · intro B h
    obtain ⟨hB,hk⟩ := mem_filter.mp h
    have he := (mem_powersetCard.mp hB).2
    have h₁ := card_sdiff_add_card_inter B A
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,by change (B ∩ A).card = m-k; omega⟩,
      mem_powersetCard.mpr ⟨fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2,hk⟩⟩
  · intro q hq
    obtain ⟨hp,hs⟩ := mem_product.mp hq
    obtain ⟨hp,h₁⟩ := mem_powersetCard.mp hp
    obtain ⟨hs,h₂⟩ := mem_powersetCard.mp hs
    obtain ⟨_,hd,h₀⟩ := restore hp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_union_of_disjoint h₀,h₁,h₂,Nat.sub_add_cancel hj]⟩,(congrArg card hd).trans h₂⟩
  · intro B _
    change (B ∩ A) ∪ (B \ A) = B
    ext
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  intro q hq
  obtain ⟨hp,hs⟩ := mem_product.mp hq
  obtain ⟨hl,hr,_⟩ := restore (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hs).1
  exact Prod.ext hl hr

end LogRank.Weave
