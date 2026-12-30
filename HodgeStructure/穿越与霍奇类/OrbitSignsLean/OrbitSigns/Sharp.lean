import OrbitSigns.Weight

namespace OrbitSigns
open Finset

variable {N I : Type*} [AddGroup N] [Fintype I] (φ : I → N →+ Bit)

def EvenFree : Prop := ∀ S : Finset I, Closed φ S → S = ∅

theorem free_achieve (hf : EvenFree φ) (t : I → Bit) (w : I → ℕ)
    (hw : ∀ i, 0 < w i) : Achieved φ t w := by
  apply (signed_criterion φ t w hw).mpr
  intro S hs
  rw [hf S hs, sum_empty]

theorem short_achieve (d : ℕ)
    (hf : ∀ S : Finset I, S.card ≤ d → Closed φ S → S = ∅)
    (t : I → Bit) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (h : weight w ≤ (d : ℤ)) : Achieved φ t w := by
  apply free_achieve φ _ t w hw
  intro S hS
  have hcard : (Fintype.card I : ℤ) ≤ weight w := by
    have hm : ∑ _i : I, (1 : ℤ) ≤ ∑ i : I, (w i : ℤ) := by
      apply sum_le_sum
      intro i _
      have := hw i
      omega
    simpa [weight] using hm
  exact hf S ((card_le_univ S).trans (by omega)) hS

theorem bad_strict (t : I → Bit) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (S : Finset I) (hc : Closed φ S) (ht : ∑ i ∈ S, t i ≠ 0) (n : N) :
    |score φ t w n| ≤ weight w - 2 := by
  obtain ⟨b,hb⟩ := choose_direction φ t w n
  have hl : 0 < loss φ t w n b := by
    have lo := loss_nonneg φ t w n b
    by_contra! h
    have hzero : loss φ t w n b = 0 := by omega
    exact ht (test_sum φ ⟨n,b,(zero_loss φ t w hw).mp hzero⟩ S hc)
  omega

def Extreme (t : I → Bit) (w : I → ℕ) (s : ℤ) : Prop :=
  (∀ n, |score φ t w n| ≤ s) ∧ ∃ n, |score φ t w n| = s

theorem smallest_gap (S : Finset I) (hc : Closed φ S) (hne : S.Nonempty) :
    ∃ t : I → Bit, Extreme φ t (fun _ => 1) (weight (fun _ : I => 1) - 2) := by
  classical
  obtain ⟨a,ha⟩ := hne
  let t : I → Bit := Pi.single a 1
  have hsum : ∑ i ∈ S, t i ≠ 0 := by
    rw [sum_eq_single_of_mem a ha]
    · simp [t]
    · intro i _ hi
      simp [t, hi]
  have h := bad_strict φ t (fun _ => 1) (by simp) S hc hsum
  have unitLoss : loss φ t (fun _ => 1) 0 0 = 1 := by
    unfold loss
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp [t]
    · intro i _ hi
      simp [t,hi]
  have lo := loss_lower φ t (fun _ => 1) 0 0
  rw [unitLoss, mul_one] at lo
  exact ⟨t,h,0,le_antisymm (h 0) lo⟩

theorem free_iff : EvenFree φ ↔
    ∀ (t : I → Bit) (w : I → ℕ), (∀ i, 0 < w i) → Achieved φ t w := by
  refine ⟨free_achieve φ, ?_⟩
  intro h S hc
  by_contra hne
  obtain ⟨t, hgap, _⟩ := smallest_gap φ S hc (ne_empty_iff_nonempty.mp hne)
  obtain ⟨n,hn⟩ := h t (fun _ => 1) (by simp)
  have := hgap n
  omega

omit [Fintype I] in
theorem closed_even (S : Finset I) (hc : Closed φ S) : 2 ∣ S.card := by
  have z := hc.1
  rw [sum_const, nsmul_one] at z
  exact (ZMod.natCast_eq_zero_iff S.card 2).mp z

theorem three (hi : Function.Injective φ) (hc : Fintype.card I ≤ 3) : EvenFree φ := by
  classical
  intro S hs
  have hz := closed_even φ S hs
  have hle := (card_le_univ S).trans hc
  have hcard : S.card = 0 ∨ S.card = 2 := by omega
  rcases hcard with h | h
  · exact card_eq_zero.mp h
  obtain ⟨a,b,hab,hS⟩ := card_eq_two.mp h
  exfalso
  apply hab
  apply hi
  ext n
  have hzero := hs.2 n
  rw [hS, sum_pair hab] at hzero
  rcases split_bit (φ a n) with h1 | h1 <;>
    rcases split_bit (φ b n) with h2 | h2 <;>
      rw [h1, h2] at hzero ⊢ <;> contradiction

end OrbitSigns
