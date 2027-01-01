import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integral length-two test for the signed component differences. -/

namespace KSGroups

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

def atom (i : I) : I → ℤ := fun j => if j = i then 1 else 0

def sqNorm (x : I → ℤ) := ∑ i, x i ^ 2

theorem roots (x : I → ℤ) (h : ∑ i, x i = 0) (hs : sqNorm x = 2) :
    ∃ i j : I, i ≠ j ∧ x = atom i - atom j := by
  have hp : ∃ i, 0 < x i := by
    by_contra! hn
    have hz := (sum_eq_zero_iff_of_nonpos (fun i (_ : i ∈ univ) => hn i)).mp h
    have he : x = 0 := funext fun i => hz i (mem_univ _)
    simp [sqNorm, he] at hs
  have hn : ∃ j, x j < 0 := by
    by_contra! hp'
    have hz := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) => hp' i)).mp h
    have he : x = 0 := funext fun i => hz i (mem_univ _)
    simp [sqNorm, he] at hs
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have ne : i ≠ j := by intro e; rw [e] at hi; omega
  unfold sqNorm at hs
  rw [← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase (univ.erase i) _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)] at hs
  have hh : 0 ≤ ∑ t ∈ (univ.erase i).erase j, x t ^ 2 :=
    sum_nonneg (fun t _ => sq_nonneg _)
  have ei : x i = 1 := by nlinarith
  have ej : x j = -1 := by nlinarith
  have hz : ∑ t ∈ (univ.erase i).erase j, x t ^ 2 = 0 := by nlinarith
  have hzero := (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (x t))).mp hz
  refine ⟨i,j,ne, ?_⟩
  funext t
  by_cases a : t = i
  · subst t; simp [atom, ne, ei]
  by_cases b : t = j
  · subst t; simp [atom, ne.symm, ej]
  have zz := hzero t (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,mem_univ _⟩⟩)
  simp [atom,a,b]
  nlinarith

theorem adjacent (x y : I → ℤ) (h : I ≃ I)
    (hx : ∑ i, x i = 0) (hs : sqNorm x = 2) (hy : ∀ i, y (h i) = x i)
    (short : sqNorm (x+y) ≤ 2) :
    ∃ i, x = atom i - atom (h i) ∨ x = atom (h i) - atom i := by
  obtain ⟨i,j,ne,eq⟩ := roots x hx hs
  by_cases f : h i = j
  · exact ⟨i, Or.inl (by rwa [f])⟩
  by_cases e : h j = i
  · exact ⟨j, Or.inr (by rwa [e])⟩
  have hsy : sqNorm y = 2 := by
    unfold sqNorm
    rw [← Equiv.sum_comp h (fun t => y t ^ 2)]
    simp_rw [hy]
    exact hs
  have hc : ∀ t, 0 ≤ x t * y t := by
    intro t
    obtain ⟨a,rfl⟩ := h.surjective t
    rw [hy,eq]
    by_cases u : a = i
    · subst a
      simp [atom,ne,f]
      split <;> omega
    by_cases w : a = j
    · subst a
      simp [atom,ne.symm,e]
      split <;> omega
    simp [atom,u,w]
  have hbound : sqNorm x + sqNorm y ≤ sqNorm (x+y) := by
    unfold sqNorm
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro t _
    rw [Pi.add_apply]
    nlinarith [hc t]
  omega

end KSGroups