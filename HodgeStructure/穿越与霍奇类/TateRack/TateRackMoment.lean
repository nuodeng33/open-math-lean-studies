import TateRackSum

namespace TateRack

open Finset
noncomputable section

variable {A : Type*} (s : Finset A) (f w : A → ℝ) (L : ℝ)

def retained := ∑ a ∈ s, if w a < L then f a else 0

theorem split_bound (hf : ∀ a ∈ s, 0 ≤ f a) (hw : ∀ a ∈ s, 0 ≤ w a) :
    L * (∑ a ∈ s, f a) ≤ L * retained s f w L + ∑ a ∈ s, w a * f a := by
  unfold retained
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  split_ifs with h
  · exact le_add_of_nonneg_right (mul_nonneg (hw a ha) (hf a ha))
  · rw [mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (not_lt.mp h) (hf a ha)

theorem split_half (hL : 0 < L)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hm : 2 * (∑ a ∈ s, w a * f a) ≤ L * ∑ a ∈ s, f a) :
    (∑ a ∈ s, f a) ≤ 2 * retained s f w L := by
  apply le_of_mul_le_mul_left _ hL
  linarith only [hm,split_bound s f w L hf hw]

end

end TateRack
