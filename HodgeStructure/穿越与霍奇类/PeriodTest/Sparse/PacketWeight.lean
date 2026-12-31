import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Basic

/-! Bounded exponent vectors and moving one unit. -/
namespace SparseHiggs
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wt (x : ι → ℕ) : ℕ := ∑ i, x i

def inc (x : ι → ℕ) (i j : ι) : ℕ := x j + if j = i then 1 else 0

def dec (x : ι → ℕ) (i j : ι) : ℕ := x j - if j = i then 1 else 0

theorem incWt (x : ι → ℕ) (i : ι) : wt (inc x i) = wt x + 1 := by
  simp [wt, inc, Finset.sum_add_distrib]

theorem decWt (x : ι → ℕ) (i : ι) (h : 0 < x i) : wt (dec x i) + 1 = wt x := by
  rw [← incWt _ i]
  congr 1
  funext j
  by_cases e : j = i
  · subst j
    simp [inc, dec]
    omega
  · simp [inc, dec, e]

def Fit (m : ι → ℕ) (q : ℕ) (x : ι → ℕ) : Prop :=
  wt x = q ∧ ∀ i, x i ≤ m i

theorem chooseFit (m : ι → ℕ) (q : ℕ) (h : q ≤ wt m) : ∃ x, Fit m q x := by
  induction q generalizing m with
  | zero => exact ⟨fun _ ↦ 0, by simp [Fit, wt]⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < m i := by
      by_contra! h0
      have hz : m = fun _ ↦ 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (h0 j)
      simp [hz, wt] at h
    have h1 := decWt m i hi
    obtain ⟨x,hx,hxm⟩ := ih (dec m i) (by omega)
    refine ⟨inc x i, (incWt x i).trans (by omega), ?_⟩
    intro j
    have hj := hxm j
    by_cases e : j = i
    · subst j
      simp [dec, inc] at hj ⊢
      omega
    · simpa [inc, e] using (show x j ≤ m j from by simpa [dec, e] using hj)

def excess (x y : ι → ℕ) : ℕ := wt fun i ↦ x i - y i

omit [DecidableEq ι] in
theorem moveIndex (x y : ι → ℕ) (h : wt x = wt y) (hne : x ≠ y) :
    ∃ i, x i < y i := by
  by_contra! neg
  apply hne
  funext i
  by_contra hni
  have hlt : wt y < wt x := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ ↦ neg j) ⟨i, mem_univ i, lt_of_le_of_ne (neg i) (Ne.symm hni)⟩
  omega

theorem stepDown (x y : ι → ℕ) {i j : ι} (hi : y i < x i) (hj : x j < y j) :
    excess (inc (dec x i) j) y + 1 = excess x y := by
  have hne : i ≠ j := by intro e; subst j; omega
  unfold excess
  rw [← incWt _ i]
  congr 1
  funext t
  by_cases ei : t = i
  · subst t
    simp [inc, dec, hne]
    omega
  by_cases ej : t = j
  · subst t
    simp [inc, dec, Ne.symm hne]
    omega
  · simp [inc, dec, ei, ej]

end SparseHiggs
