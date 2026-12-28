module

public import Pools.Final

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J I S : Type} [Fintype S] [Fintype J] [DecidableEq J] [Nonempty S]
  {Y : S → ℕ} {ρ : ℝ}

open Classical in
def bit (P : Prop) : ℝ := if P then 1 else 0

lemma bit_yes {P : Prop} (h : P) : bit P = 1 := by rw [bit,ite_eq_left h]
lemma bit_no {P : Prop} (h : ¬P) : bit P = 0 := by rw [bit,ite_eq_right h]

lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit;split <;>norm_num
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit;split <;>norm_num

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases p : P
  · rw [bit_yes p,bit_yes (h p)]
  rw [bit_no p];exact bit_nonneg Q

lemma bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases p : P
  · rw [bit_yes p,one_mul,and_iff_right p]
  rw [bit_no p,zero_mul,bit_no (fun h => p h.1)]

omit [Nonempty S] in
lemma unique_test (cap : ∀ a, atom Y a ≤ ρ) (pos : 0 ≤ ρ) (P : S → Prop)
    (pin : ∀ s t, P s → P t → Y s = Y t) :
    (𝔼 s, bit (P s)) ≤ ρ := by
  by_cases ex : ∃ s, P s
  · obtain ⟨s,hs⟩ := ex
    apply le_trans _ (cap (Y s))
    apply avg_mono
    intro t
    by_cases ht : P t
    · rw [bit_yes ht,ite_eq_left (pin _ _ ht hs)]
    rw [bit_no ht];split <;>norm_num
  push Not at ex
  simp only [bit_no (ex _),expect_const_zero,pos]

theorem pinned [DecidableEq I] (P : I → (J → S) → Prop)
    (cap : ∀ a, atom Y a ≤ ρ) (pos : 0 ≤ ρ)
    (L : Finset I)
    (free : ∀ i ∈ L, ∃ j : J,
      (∀ x : J → S, ∀ a b, P i (Function.update x j a) → P i (Function.update x j b) →
        Y a = Y b) ∧
      ∀ k ∈ L, k ≠ i → ∀ x a, P k (Function.update x j a) ↔ P k x) :
    (𝔼 x, bit (∀ i ∈ L, P i x)) ≤ ρ^L.card := by
  induction L using Finset.induction_on with
  | empty => simp [bit]
  | @insert i L hi ih =>
    obtain ⟨j,pin,old⟩ := free i (mem_insert_self ..)
    have prev := ih (fun k hk => by
      obtain ⟨s,p,no⟩ := free _ (mem_insert_of_mem hk)
      exact ⟨s,p,fun u hu => no _ (mem_insert_of_mem hu)⟩)
    rw [refresh_one (T := fun _ => S) j,card_insert_of_notMem hi,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left prev pos)
    rw [Finset.mul_expect]
    apply avg_mono
    intro x
    have same (a : S) : (∀ k ∈ L, P k (Function.update x j a)) ↔ ∀ k ∈ L, P k x :=
      forall_congr' fun k => forall_congr' fun hk =>
        old _ (mem_insert_of_mem hk) (by intro eq;exact hi (eq ▸ hk)) x a
    simp only [Finset.forall_mem_insert,same,bit_and]
    rw [←Finset.expect_mul]
    exact mul_le_mul_of_nonneg_right (unique_test cap pos _ (pin x)) (bit_nonneg _)

end
end MultiplicationBudget.Pools
