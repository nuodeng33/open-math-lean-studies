import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

namespace PairedEndpoints
open Finset

variable {I X : Type*} [LinearOrder I]

theorem alternating (s : Finset I) :
    2 * ∑ i ∈ s, (-1 : ℤ)^((s.filter (· < i)).card) = 1 - (-1 : ℤ)^s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun x => lt_irrefl _ (ha a x)
    have hf : (insert a s).filter (· < a) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem]
      exact ha
    rw [sum_insert hn, hf, card_insert_of_notMem hn]
    have hs : ∑ i ∈ s, (-1 : ℤ)^(((insert a s).filter (· < i)).card) =
        ∑ i ∈ s, (-1 : ℤ)^((s.filter (· < i)).card) := by
      apply sum_congr rfl
      intro i hi
      rw [filter_insert, ite_eq_right (not_lt_of_ge (ha i hi).le)]
    rw [hs, mul_add, ih, pow_succ]
    ring

theorem alternating_even (s : Finset I) (hs : Even s.card) :
    ∑ i ∈ s, (-1 : ℤ)^((s.filter (· < i)).card) = 0 := by
  have h := alternating s
  rw [hs.neg_one_pow, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (by decide)

variable [Fintype I] [DecidableEq X]

def above (A : I → Finset X) (i : I) : Finset I :=
  univ.filter (fun j => j < i ∧ A i ⊆ A j)

def direction (A : I → Finset X) (i : I) : ℤ :=
  (-1 : ℤ)^(above A i).card

def visits (A : I → Finset X) (x : X) : Finset I :=
  univ.filter (fun i => x ∈ A i)

def Nested (A : I → Finset X) : Prop :=
  ∀ i j, i < j → ∀ x ∈ A i, x ∈ A j → A j ⊆ A i

theorem unit_sign (A : I → Finset X) (i : I) :
    direction A i = 1 ∨ direction A i = -1 := neg_one_pow_eq_or ℤ _

theorem chain (A : I → Finset X) (h : Nested A) (x : X) (i : I) (hi : x ∈ A i) :
    above A i = (visits A x).filter (· < i) := by
  ext j
  simp only [above, visits, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨lt, sub⟩ => ⟨sub hi, lt⟩, fun ⟨hj, lt⟩ => ⟨lt, h j i lt x hj hi⟩⟩

theorem balance (A : I → Finset X) (h : Nested A) (x : X)
    (he : Even (visits A x).card) :
    ∑ i ∈ visits A x, direction A i = 0 := by
  rw [← alternating_even _ he]
  apply sum_congr rfl
  intro i hi
  have hx := (mem_filter.mp hi).2
  rw [direction, chain A h x i hx]

variable [Fintype X]

theorem weighted (A : I → Finset X)
    (h : Nested A) (he : ∀ x, Even (visits A x).card) (w : X → ℤ) :
    ∑ i, direction A i * ∑ x ∈ A i, w x = 0 := by
  have expand (i : I) :
      (∑ x ∈ A i, w x) = ∑ x, if x ∈ A i then w x else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [expand, Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [← sum_filter, ← Finset.sum_mul, show (univ.filter (fun i => x ∈ A i)) = visits A x from rfl,
    balance A h x (he x), zero_mul]

end PairedEndpoints
