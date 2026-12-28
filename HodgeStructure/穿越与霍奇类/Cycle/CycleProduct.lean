import CycleBase

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu.Renewal

/-- After grouping equal product frequencies, only their distinct count
is needed for a block of zeros to force vanishing at every index. -/
theorem product_modes {J : Type} [Fintype J] {r N b : ℕ}
    (a w : J → Fin r → ℂ) (ha : ∀ j i, a j i ≠ 0)
    (hN : (Finset.image (fun i : J → Fin r => ∏ j, a j (i j)) univ).card ≤ N)
    (h : ∀ n : ℕ, n < N → (∏ j, ∑ i, w j i * (a j i)^(b+n)) = 0)
    (t : ℕ) : (∏ j, ∑ i, w j i * (a j i)^t) = 0 := by
  let A (i : J → Fin r) := ∏ j, a j (i j)
  let W (i : J → Fin r) := ∏ j, w j (i j)
  let S := univ.image A
  let coeff (z : ℂ) := ∑ i ∈ univ with A i = z, W i
  have h0 : (0 : ℂ) ∉ S := by
    intro hz
    obtain ⟨i, _, hi⟩ := mem_image.mp hz
    exact (prod_ne_zero_iff.mpr (fun j _ => ha j (i j))) hi
  have expand (m : ℕ) :
      (∏ j, ∑ i, w j i * (a j i)^m) = ∑ z ∈ S, coeff z * z^m := by
    rw [Fintype.prod_sum (fun j i => w j i * (a j i)^m)]
    symm
    apply Finset.sum_image'
    intro i _
    unfold coeff
    rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [prod_mul_distrib, prod_pow, ← (mem_filter.mp hk).2]
  have vanish : ∀ n < S.card, (∑ z ∈ S, coeff z * z^(b+n)) = 0 := by
    intro n hn
    rw [← expand, h n (lt_of_lt_of_le hn hN)]
  rw [expand, OrderWindow.backward S h0 coeff b vanish t]

/-- A uniform bound independent of collisions among product frequencies. -/
theorem product_propagates {J : Type} [Fintype J] {r N b : ℕ}
    (a w : J → Fin r → ℂ) (ha : ∀ j i, a j i ≠ 0)
    (hN : r^Fintype.card J ≤ N)
    (h : ∀ n : ℕ, n < N → (∏ j, ∑ i, w j i * (a j i)^(b+n)) = 0)
    (t : ℕ) : (∏ j, ∑ i, w j i * (a j i)^t) = 0 := by
  refine product_modes a w ha (card_image_le.trans ?_) h t
  rw [card_univ, Fintype.card_fun, Fintype.card_fin]
  exact hN

end SpectralMenu.Renewal
end
