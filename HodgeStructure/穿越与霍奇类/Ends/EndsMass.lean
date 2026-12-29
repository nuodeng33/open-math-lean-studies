import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
noncomputable section
namespace EndCosts

variable {ι α : Type*} [Fintype α]
open scoped Classical

abbrev Row (ι : Type*) := ι → ℤ

def off (i : ι) (x y : Row ι) := ∀ j, j ≠ i → x j = y j

def Match (v : α → Row ι) (i : ι) : Prop :=
  ∀ f : Row ι → ℤ, (∀ x y, off i x y → f x = f y) →
    ∑ a, f (v a) = ∑ a, f (-v a)

def Balanced (v : α → Row ι) : Prop :=
  ∀ f : Row ι → ℤ, ∑ a, f (v a) = ∑ a, f (-v a)

structure Hidden (v : α → Row ι) : Prop where
  each : ∀ i, Match v i
  missing : ¬ Balanced v

def mass (v : α → Row ι) (x : Row ι) : ℤ :=
  (∑ a, if v a = x then (1:ℤ) else 0) - ∑ a, if -v a = x then (1:ℤ) else 0

def both (v : α → Row ι) : Finset (Row ι) :=
  univ.image v ∪ univ.image (fun a => -v a)

def live (v : α → Row ι) : Finset (Row ι) := (both v).filter (fun x => mass v x ≠ 0)

theorem pair_sum (v : α → Row ι) (f : Row ι → ℤ) :
    ∑ x ∈ live v, mass v x * f x = (∑ a, f (v a)) - ∑ a, f (-v a) := by
  have hl : ∑ x ∈ live v, mass v x * f x = ∑ x ∈ both v, mass v x * f x :=
    sum_subset (filter_subset _ _) (by
      intro x hx hn
      have hz : mass v x = 0 := by simpa [live,hx] using hn
      rw [hz, zero_mul])
  rw [hl]
  simp only [mass, sub_mul,sum_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_ite_eq]
    simp [both]
  · rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_ite_eq]
    simp [both]

theorem opposed (v : α → Row ι) (x : Row ι) : mass v (-x) = -mass v x := by
  simp only [mass, neg_inj, neg_sub]
  simp [← neg_eq_iff_eq_neg]

theorem live_iff (v : α → Row ι) (x : Row ι) : x ∈ live v ↔ mass v x ≠ 0 := by
  simp only [live,mem_filter]
  refine ⟨And.right,fun hn => ⟨?_,hn⟩⟩
  by_contra h
  simp [both] at h
  simp [mass,h.1,h.2] at hn

theorem has_live {v : α → Row ι} (h : Hidden v) : (live v).Nonempty := by
  by_contra he
  apply h.missing
  intro f
  have ht := pair_sum v f
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at ht
  exact sub_eq_zero.mp ht.symm

theorem total (v : α → Row ι) : #(live v) ≤ 2 * Fintype.card α := by
  apply le_trans (card_le_card (show live v ⊆ both v from filter_subset _ _))
  apply le_trans (card_union_le _ _)
  rw [two_mul]
  exact add_le_add (card_image_le.trans_eq (card_univ)) (card_image_le.trans_eq (card_univ))

theorem marginal {v : α → Row ι} (h : Hidden v) (i : ι) (x : Row ι) :
    ∑ y ∈ (live v).filter (off i x), mass v y = 0 := by
  let f : Row ι → ℤ := fun y => if off i x y then 1 else 0
  have hm := h.each i f (by
    intro y z hy
    have hh : off i x y ↔ off i x z :=
      ⟨fun a j hj => (a j hj).trans (hy j hj),
       fun a j hj => (a j hj).trans (hy j hj).symm⟩
    simp [f,hh])
  have ht := pair_sum v f
  rw [hm,sub_self] at ht
  simpa [sum_filter,f] using ht

end EndCosts
end