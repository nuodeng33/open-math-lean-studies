import JetCostDimension

namespace JetCost

open Finset

variable {ι : Type*} (s : Finset ι) (f : ι → ℕ)

theorem sample_lower (floor : ℕ) (hf : ∀ i ∈ s, floor ≤ f i) :
    s.card * floor ≤ ∑ i ∈ s, f i := by
  simpa using (Finset.sum_le_sum hf : ∑ _i ∈ s, floor ≤ ∑ i ∈ s, f i)

theorem sample_upper (cap : ℕ) (hf : ∀ i ∈ s, f i ≤ cap) :
    ∑ i ∈ s, f i ≤ s.card * cap := by
  simpa using (Finset.sum_le_sum hf : ∑ i ∈ s, f i ≤ ∑ _i ∈ s, cap)

theorem excess [DecidableEq ι] (t : Finset ι) (sub : t ⊆ s)
    (floor cap : ℕ) (good : ∀ i ∈ s, i ∉ t → f i = floor)
    (bound : ∀ i ∈ s, f i ≤ cap) :
    ∑ i ∈ s, f i ≤ s.card * floor + t.card * cap := by
  have a := sample_upper t f cap fun i hi => bound i (sub hi)
  have b : ∑ i ∈ s \ t, f i ≤ s.card * floor := by
    apply le_trans (b := (s \ t).card * floor)
    · apply sample_upper
      intro i hi
      exact (good i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).le
    · exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  exact (sum_sdiff sub).symm.le.trans (Nat.add_le_add b a)

theorem detect_floor [DecidableEq ι] (t : Finset ι) (sub : t ⊆ s)
    (floor cap h : ℕ) (good : ∀ i ∈ s, i ∉ t → f i = floor)
    (bound : ∀ i ∈ s, f i ≤ cap)
    (small : t.card * cap + 1 < s.card)
    (mass : s.card * h ≤ (∑ i ∈ s, f i) + 1) : h ≤ floor := by
  have e := excess s f t sub floor cap good bound
  by_contra hn
  have k := Nat.mul_le_mul_left s.card (show floor+1 ≤ h by omega)
  rw [Nat.mul_add,Nat.mul_one] at k
  omega

theorem fixed_bound [DecidableEq ι] (t : Finset ι) (sub : t ⊆ s)
    (floor cap h : ℕ) (low : ∀ i ∈ s, floor ≤ f i)
    (good : ∀ i ∈ s, i ∉ t → f i = floor)
    (bound : ∀ i ∈ s, f i ≤ cap) (small : t.card * cap + 1 < s.card)
    (mass : s.card * h ≤ (∑ i ∈ s, f i) + 1) :
    ∀ i ∈ s, h ≤ f i := fun i hi =>
  (detect_floor s f t sub floor cap h good bound small mass).trans (low i hi)

end JetCost
