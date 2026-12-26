module

public import Pools.Equal

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] {h : ℕ} {Y : S → ℕ} {ρ w : ℝ}

def openPairs (F : Finset (Quarters (Entries h))) :=
  univ.filter fun i : Fin h => ∃ q, leaf i q ∉ F

lemma paid_pairs (F : Finset (Quarters (Entries h))) :
    8*((univ : Finset (Fin h)) \ openPairs F).card ≤ F.card := by
  let U := ((univ : Finset (Fin h)) \ openPairs F) ×ˢ (univ : Finset Octet)
  have sub : U.image (Function.uncurry leaf) ⊆ F := by
    intro a ha
    obtain ⟨⟨i,q⟩,hi,rfl⟩ := mem_image.mp ha
    have no := (mem_sdiff.mp (mem_product.mp hi).1).2
    by_contra off
    exact no (mem_filter.mpr ⟨mem_univ i,q,off⟩)
  have le := card_le_card sub
  rw [card_image_of_injective _ (leaf_injective _),card_product,card_univ,
    show Fintype.card Octet = 8 from by simp [Octet,Fintype.card_prod],mul_comm] at le
  exact le

theorem equal_test (cap : ∀ a, atom Y a ≤ ρ) (pos : 0 ≤ ρ)
    (cost : 1 ≤ ρ*w^8) (ww : 1 ≤ w) :
    Resilient Y (fun z : Quarters (Entries h) → ℕ => equal (pairs (pairs z))) (ρ^h) w := by
  refine ⟨by positivity,fun _ => bit_nonneg _,?_⟩
  intro F g
  let R := openPairs F
  let U := (univ : Finset (Fin h)) \ R
  have bound : (𝔼 x, bit (∀ i ∈ R, eventAt Y F g i x)) ≤ ρ^R.card := by
    apply pinned _ cap pos
    intro i hi
    obtain ⟨q,hq⟩ := (mem_filter.mp hi).2
    exact ⟨leaf i q,fixes hq,fun j _ ne => independent ne⟩
  apply le_trans (b := (𝔼 x, bit (∀ i ∈ R, eventAt Y F g i x)))
    (avg_mono fun _ => bit_mono (fun h i _ => h i))
  apply bound.trans
  have total : R.card+U.card = h := by
    rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  apply (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := U.card) cost)).trans
  rw [mul_pow,←mul_assoc,←pow_add,total,←pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ww (paid_pairs F)) (by positivity)

end
end MultiplicationBudget.Pools
