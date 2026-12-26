module

public import Specialization.Sumset

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Variations.Route ReverseBounds

variable {K : Type} [Field K] [CharZero K] {P : Route K} {p : K[X]}
  {D : Finset ℕ} {b n k l r : ℕ}

/-- The terminal set of multiplier degrees need not be the sensitivity
space of a newly evaluated program. It belongs to the same reduction
as the prefix, so the two product-space rank bounds apply together. -/
structure Constraint (D : Finset ℕ) (k l r c : ℕ) : Prop where
  exists_set : ∃ A : Finset ℕ,
    (k+2)*(2*l+1)+r+c ≤ (k+2)*A.card + totalCost (k+l) ∧
    (overflows r D A).card+r+c ≤ totalCost (k+l)

lemma Constraint.high (h : Constraint D k l r b) {S : Finset ℕ} (sub : S ⊆ D)
    (high : ∀ x ∈ S, r < x) :
    ∃ A : Finset ℕ, (k+2)*(2*l+1)+r+b ≤ (k+2)*A.card + totalCost (k+l) ∧
      (sums S A).card+r+b ≤ totalCost (k+l) := by
  obtain ⟨A,size,rank⟩ := h.exists_set
  have relation : sums S A ⊆ overflows r D A := by
    intro j hj
    obtain ⟨x,hx,y,hy,rfl⟩ := (sum_mem_iff j).mp hj
    exact Finset.mem_filter.mpr ⟨(sum_mem_iff _).mpr ⟨x,sub hx,y,hy,rfl⟩,
      (high _ hx).trans_le (Nat.le_add_right ..)⟩
  exact ⟨A,size,by have := Finset.card_le_card relation;omega⟩

theorem Reached.constraint (reached : Reached P k D) (valid : P.Valid b (k+l))
    (hit : p ∈ P.V (k+l)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    Constraint D k l r (P.charges k) := by
  obtain ⟨_,_,tab,_⟩ := reached
  obtain ⟨_,_,cut⟩ := valid.cut hit hd hi
  exact ⟨specialized_cut cut tab⟩

lemma prior_charges {i : ℕ} (P : Route K) (le : i ≤ k) : P.charges i ≤ P.charges k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono le)

theorem Reached.earlier (reached : Reached P k D) (valid : P.Valid b n)
    (hit : p ∈ P.V n) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (cut : k+l=n) {i : ℕ} (le : i ≤ k) : Constraint D k l r (P.charges i) := by
  subst n
  obtain ⟨A,size,rank⟩ := (reached.constraint valid hit hd hi).exists_set
  have cost := prior_charges P le
  exact ⟨A,by omega,by omega⟩

end
end MultiplicationBudget.Specialization
