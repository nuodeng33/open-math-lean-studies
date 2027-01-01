import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LabelBudget
open Finset

def weight (w : Finset ℕ) : ℕ := ∑ j ∈ w, (j + 1)

def tri (m : ℕ) : ℕ := weight (range m)

@[simp] theorem tri_zero : tri 0 = 0 := by simp [tri, weight]

@[simp] theorem tri_step (m : ℕ) : tri (m+1) = tri m + (m+1) := by
  simp [tri, weight, sum_range_succ]

theorem twice (m : ℕ) : 2 * tri m = m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tri_step,Nat.mul_add,ih]
    ring

theorem tri_le {x y : ℕ} (h : x ≤ y) : tri x ≤ tri y := by
  have : x*(x+1) ≤ y*(y+1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
  rw [← twice,← twice] at this
  omega

theorem dense (w : Finset ℕ) :
    tri #w ≤ weight w ∧ (tri #w = weight w → w = range #w) := by
  induction w using Finset.strongInductionOn
  · rename_i w ih
    rcases w.eq_empty_or_nonempty with he|hne
    · simp [he,weight]
    let a := w.max' hne
    have ha : a ∈ w := max'_mem _ _
    set t := w.erase a
    have tc : #t + 1 = #w := card_erase_add_one ha
    have ts : t ⊆ range a := by
      intro x hx
      obtain ⟨hne',hx'⟩ := mem_erase.mp hx
      exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ hx') hne')
    have ta : #t ≤ a := by simpa only [card_range] using card_le_card ts
    obtain ⟨le,eq⟩ := ih t (erase_ssubset ha)
    have tw : weight t + (a + 1) = weight w := sum_erase_add _ _ ha
    rw [← tc,tri_step,← tw]
    refine ⟨Nat.add_le_add le (Nat.succ_le_succ ta),fun h => ?_⟩
    have ht := eq (by omega)
    have hta : a = #t := by omega
    rw [range_add_one,← ht,← hta]
    exact (insert_erase ha).symm

theorem tangent (a k : ℕ) :
    (a+1)*k ≤ tri k + tri a ∧
      ((a+1)*k = tri k + tri a ↔ k=a ∨ k=a+1) := by
  have ha := twice a
  have hk := twice k
  rcases lt_trichotomy k a with h|rfl|h
  · have hs : (a+1)*k < tri k + tri a := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    omega
  · have he : (k+1)*k = tri k + tri k := by nlinarith
    omega
  · rcases Nat.eq_or_lt_of_le h with h'|h'
    · subst k
      have he : (a+1)*a.succ = tri a.succ + tri a := by nlinarith
      omega
    · have hs : (a+1)*k < tri k + tri a := by
        obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h'
        nlinarith
      omega

end LabelBudget
