import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
namespace BlockPenalty
open Finset
variable {ι K J : Type} [Field K]

/- Column and row indices are finite. A column is active if some entry
is nonzero. No hypothesis on the characteristic of K. -/

variable [Fintype ι] [Fintype J] [DecidableEq K]
def active (v : ι → J → K) : Finset J :=
  univ.filter fun j => ∃ i, v i j ≠ 0

noncomputable def rowRank (v : ι → J → K) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range v))

theorem column_bound (v : ι → J → K) (w : ℕ)
    (hw : ∀ i, (univ.filter fun j => v i j ≠ 0).card ≤ w) :
    (active v).card ≤ rowRank v*w := by
  classical
  have he := linearIndepOn_empty K v
  have hs : (∅ : Set ι) ⊆ Set.univ := Set.empty_subset _
  let B := he.extend hs
  have hl : LinearIndependent K (fun i : B => v i) := he.linearIndepOn_extend hs
  have hb : Submodule.span K (Set.range (fun i : B => v i)) =
      Submodule.span K (Set.range v) := by
    have h : Set.range (fun i : B => v i) = v '' B := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,rfl⟩
    rw [h,he.span_image_extend_eq_span_image hs,Set.image_univ]
  have hc : B.toFinset.card = rowRank v := by
    rw [Set.toFinset_card,rowRank,← hb,finrank_span_eq_card hl]
  let supp := fun i => univ.filter fun j => v i j ≠ 0
  have ha : active v ⊆ B.toFinset.biUnion supp := by
    intro j hj
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    by_contra h
    have hv : v i ∈ Submodule.span K (Set.range (fun i : B => v i)) := by
      rw [hb]
      exact Submodule.subset_span (Set.mem_range_self i)
    apply hi
    refine Submodule.span_induction (p := fun x _ => x j = 0) ?_ rfl ?_ ?_ hv
    · rintro _ ⟨a,rfl⟩
      by_contra hn
      exact h (mem_biUnion.mpr ⟨a.val,Set.mem_toFinset.mpr a.property,
        mem_filter.mpr ⟨mem_univ j,hn⟩⟩)
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro a x _ hx
      simp [hx]
  calc
    _ ≤ (B.toFinset.biUnion supp).card := card_le_card ha
    _ ≤ ∑ i ∈ B.toFinset, (supp i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ B.toFinset, w := sum_le_sum fun i _ => hw i
    _ = rowRank v*w := by simp [hc]

theorem capacity_bound (v : ι → J → K) (N b : ℕ) (left right : J → ℕ)
    (hw : ∀ i, (univ.filter fun j => v i j ≠ 0).card ≤ 2226)
    (hl : 105*N ≤ ∑ j, left j)
    (hr : ∑ j, right j ≤ 420*N)
    (hb : ∀ j, left j ≤ b)
    (hex : ∀ j, j ∉ active v → 6*left j ≤ right j) :
    N ≤ 64*b*rowRank v := by
  classical
  have h₁ : ∑ j ∈ active v, left j ≤ rowRank v*2226*b := by
    calc
      _ ≤ ∑ _ ∈ active v, b := sum_le_sum fun j _ => hb j
      _ = (active v).card*b := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (column_bound v _ hw)
  have h₂ : 6 * ∑ j ∈ (active v)ᶜ, left j ≤ 420*N := by
    rw [mul_sum]
    exact le_trans (sum_le_sum fun j h => hex j (mem_compl.mp h))
      (le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _) hr)
  rw [← sum_add_sum_compl (active v) left] at hl
  have h₃ : 35*N ≤ rowRank v*2226*b := by omega
  nlinarith [Nat.zero_le (b*rowRank v)]

end BlockPenalty
