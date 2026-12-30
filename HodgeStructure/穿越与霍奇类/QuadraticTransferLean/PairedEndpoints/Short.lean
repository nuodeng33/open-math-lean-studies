import PairedEndpoints.Balance
import Mathlib.Data.Nat.ModEq

namespace PairedEndpoints
open Finset

variable {I X : Type*} [Fintype I] [DecidableEq I]

theorem short_part (w : I → ℤ) (s : I → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (he : ∑ i, s i * w i = 0)
    (hc : Fintype.card I ≤ 5) :
    ∃ A : Finset I, A.card ≤ 2 ∧ ∑ i, w i = 2 * ∑ i ∈ A, w i := by
  let A := univ.filter (fun i => s i = 1)
  have h1 : ∑ i ∈ A, s i * w i = ∑ i ∈ A, w i := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2, one_mul]
  have h2 : ∑ i ∈ Aᶜ, s i * w i = -∑ i ∈ Aᶜ, w i := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hn : s i ≠ 1 := fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [(hs i).resolve_left hn, neg_one_mul]
  rw [← A.sum_add_sum_compl, h1, h2] at he
  have hw := A.sum_add_sum_compl w
  have hk := A.card_add_card_compl
  by_cases h : A.card ≤ 2
  · exact ⟨A, h, by omega⟩
  · exact ⟨Aᶜ, by omega, by omega⟩

theorem short_zero (w : I → ℤ) (s : I → ℤ) (M : ℤ) (hM : 0 < M)
    (hw : ∀ i, |w i| < M) (hd : 4*M ∣ ∑ i, w i)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (he : ∑ i, s i * w i = 0)
    (hc : Fintype.card I ≤ 5) : ∑ i, w i = 0 := by
  obtain ⟨A, hA, h⟩ := short_part w s hs he hc
  have he' : |∑ i ∈ A, w i| < 2*M := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs w A)
    calc
      _ ≤ ∑ _i ∈ A, (M-1) := sum_le_sum fun i _ => by have := hw i; omega
      _ = ↑A.card * (M-1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (M-1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      _ < 2*M := by omega
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  have := abs_lt.mp he'
  omega

variable [LinearOrder I] [DecidableEq X] [Fintype X]

omit [DecidableEq I] in
theorem weighted_all (A : I → Finset X) (h : Nested A)
    (he : ∀ x, Even (visits A x).card) :
    ∃ s : I → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ w : X → ℤ, ∑ i, s i * ∑ x ∈ A i, w x = 0 :=
  ⟨direction A, unit_sign A, weighted A h he⟩

omit [DecidableEq I] in
theorem short_nested (A : I → Finset X) (h : Nested A)
    (he : ∀ x, Even (visits A x).card) (w : X → ℤ)
    (M : ℤ) (hM : 0 < M)
    (hw : ∀ i, |∑ x ∈ A i, w x| < M)
    (hd : 4*M ∣ ∑ i, ∑ x ∈ A i, w x)
    (hc : Fintype.card I ≤ 5) : ∑ i, ∑ x ∈ A i, w x = 0 := by
  obtain ⟨s, hs, hbal⟩ := weighted_all A h he
  exact short_zero _ s M hM hw hd hs (hbal w) hc

def residues {N : ℕ} (m u : ℕ) : Finset (Fin N) :=
  univ.filter (fun j => Nat.ModEq m j.val u)

omit [DecidableEq I] [Fintype I] in
theorem residues_nested (N : ℕ) (m u : I → ℕ) (h : ∀ i j, i < j → m i ∣ m j) :
    Nested (fun i => residues (N := N) (m i) (u i)) := by
  intro i j hij x hx hy y hxy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  have h3 := (mem_filter.mp hxy).2
  exact mem_filter.mpr ⟨mem_univ _, ((h3.trans h2.symm).of_dvd (h i j hij)).trans h1⟩

omit [DecidableEq I] in
theorem oriented (A : I → Finset X) (h : Nested A)
    (he : ∀ x, Even (visits A x).card)
    (w : X → ℤ) (u eps : I → ℤ)
    (hsg : ∀ i, eps i = 1 ∨ eps i = -1)
    (hval : ∀ i, eps i * u i = ∑ x ∈ A i, w x) :
    ∃ s : I → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∑ i, s i * u i = 0 := by
  obtain ⟨s, hs, hbal⟩ := weighted_all A h he
  refine ⟨fun i => s i * eps i, ?_, ?_⟩
  · intro i
    rcases hs i with hi | hi <;> rcases hsg i with hj | hj <;> simp [hi,hj]
  · simp_rw [mul_assoc, hval]
    exact hbal w

omit [DecidableEq I] in
theorem short_oriented (A : I → Finset X) (h : Nested A)
    (he : ∀ x, Even (visits A x).card)
    (w : X → ℤ) (u eps : I → ℤ)
    (hsg : ∀ i, eps i = 1 ∨ eps i = -1)
    (hval : ∀ i, eps i * u i = ∑ x ∈ A i, w x)
    (M : ℤ) (hM : 0 < M) (hw : ∀ i, |u i| < M)
    (hd : 4*M ∣ ∑ i, u i) (hc : Fintype.card I ≤ 5) : ∑ i, u i = 0 := by
  obtain ⟨s, hs, hb⟩ := oriented A h he w u eps hsg hval
  exact short_zero _ s M hM hw hd hs hb hc

end PairedEndpoints
