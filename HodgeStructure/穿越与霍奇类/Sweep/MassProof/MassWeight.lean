import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.DivMod

/-! Signed terms are indexed with repetitions. A coefficient c therefore contributes
    |c| entries, each carrying its own sign in the residue column. -/
namespace MassWeight
open Finset

variable {I : Type*} [Fintype I] {N : ℤ} {d r : I → ℤ}

theorem period {R : ℤ} (hn : R ≠ 0) (hd : N ∣ R) : N ≤ |R| :=
  Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)

theorem upper (hb : ∀ i, |r i| ≤ d i) :
    |∑ i, r i| ≤ ∑ i, d i :=
  (abs_sum_le_sum_abs r univ).trans (sum_le_sum fun i _ => hb i)

theorem lower (hb : ∀ i, |r i| ≤ d i)
    (hn : ∑ i, r i ≠ 0) (hd : N ∣ (∑ i, r i)) : N ≤ ∑ i, d i :=
  (period hn hd).trans (upper hb)

theorem signed (hb : ∀ i, |r i| ≤ d i) (he : ∑ i, d i = N)
    (hn : ∑ i, r i ≠ 0) (hd : N ∣ (∑ i, r i)) :
    ((∑ i, r i) = N ∧ ∀ i, r i = d i) ∨
    ((∑ i, r i) = -N ∧ ∀ i, r i = - d i) := by
  have eq := le_antisymm ((upper hb).trans_eq he) (period hn hd)
  rcases le_total 0 (∑ i, r i) with h | h
  · rw [abs_of_nonneg h] at eq
    refine Or.inl ⟨eq, fun i => ?_⟩
    exact (sum_eq_sum_iff_of_le (s:=univ) (f:=r) (g:=d)
      (fun j _ => (le_abs_self _).trans (hb j))).mp (eq.trans he.symm) i (mem_univ i)
  · rw [abs_of_nonpos h] at eq
    refine Or.inr ⟨neg_eq_iff_eq_neg.mp eq, fun i => ?_⟩
    have hh : ∑ j, - r j = ∑ j, d j := by rw [sum_neg_distrib,eq,he]
    exact neg_eq_iff_eq_neg.mp
      ((sum_eq_sum_iff_of_le (s:=univ) (f:=fun j => - r j) (g:=d)
        (fun j _ => by have heq := (abs_le.mp (hb j)).1; omega)).mp hh i (mem_univ i))

theorem absHit (hb : ∀ i, |r i| ≤ d i) (he : ∑ i, d i = N)
    (hn : ∑ i, r i ≠ 0) (hd : N ∣ (∑ i, r i)) (i : I) : |r i| = d i := by
  have hp := (abs_nonneg (r i)).trans (hb i)
  rcases signed hb he hn hd with h | h
  · rw [h.2 i,abs_of_nonneg hp]
  · rw [h.2 i,abs_neg,abs_of_nonneg hp]

theorem hitRelation (hb : ∀ i, |r i| ≤ d i) (he : ∑ i, d i = N)
    (hn : ∑ i, r i ≠ 0) (hd : N ∣ (∑ i, r i)) (i : I) :
    d i * (∑ j, r j) = N * r i := by
  rcases signed hb he hn hd with h | h
  · rw [h.1,h.2 i,mul_comm]
  · rw [h.1,h.2 i,mul_neg,mul_neg,mul_comm]

end MassWeight
