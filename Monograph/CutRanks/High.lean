module

public import CutRanks.FinitePivots

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] {V U E : Space K} {p : K[X]} {D P A : Finset ℕ}
  {k l r c n m b : ℕ}

def sums (D P : Finset ℕ) := (D ×ˢ P).image (fun x => x.1+x.2)
def overflows (r : ℕ) (D P : Finset ℕ) := (sums D P).filter (fun j => r < j)

lemma sum_mem_iff (j : ℕ) : j ∈ sums D P ↔ ∃ a ∈ D, ∃ b ∈ P, a+b = j := by
  rw [sums,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,eq⟩
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact ⟨a,ha,b,hb,eq⟩
  rintro ⟨a,ha,b,hb,eq⟩
  exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,eq⟩

lemma pivot_sums (hv : Pivots V D) (hu : Pivots U P) (hv' : Bound V n) (hu' : Bound U m)
    (r : ℕ) : (overflows r D P).card + (r+1) ≤ finrank K ↥(V*U ⊔ low K r) := by
  obtain ⟨Q,hq,card⟩ := finite_pivots ((hv'.mul hu').sup (low_bound K r)).finite
  have dis : Disjoint (overflows r D P) (Finset.range (r+1)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact (Finset.mem_filter.mp hj).2.not_ge (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))
  rw [←card,←Finset.card_range (r+1),←Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro j hj
  apply (hq j).mpr
  rcases Finset.mem_union.mp hj with high|small
  · obtain ⟨a,ha,b,hb,rfl⟩ := (sum_mem_iff j).mp (Finset.mem_filter.mp high).1
    obtain ⟨f,hf,nf,rfl⟩ := (hv _).mp ha
    obtain ⟨g,hg,ng,rfl⟩ := (hu _).mp hb
    exact ⟨f*g,Submodule.mem_sup_left (mul_mem_mul hf hg),mul_ne_zero nf ng,natDegree_mul nf ng⟩
  refine ⟨X^j,Submodule.mem_sup_right (mem_low.mpr ?_),pow_ne_zero _ X_ne_zero,natDegree_X_pow j⟩
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp small)

theorem Cut.high (h : Cut k l r c V U E) (hv : Pivots V D) (hu : Pivots U P) :
    (overflows r D P).card+r+c ≤ totalCost (k+l) := by
  have := pivot_sums hv hu h.left h.right r
  have := h.combined
  omega

theorem Cut.large_sums (h : Cut k l r c V U E) (hv : Pivots V D) (hu : Pivots U P)
    (ha : A ⊆ D) (high : ∀ j ∈ A, r < j) : (sums A P).card+r+c ≤ totalCost (k+l) := by
  have sub : sums A P ⊆ overflows r D P := by
    intro j hj
    obtain ⟨a,h₁,b,h₂,rfl⟩ := (sum_mem_iff j).mp hj
    exact Finset.mem_filter.mpr ⟨(sum_mem_iff _).mpr ⟨a,ha h₁,b,h₂,rfl⟩,
      (high _ h₁).trans_le (Nat.le_add_right ..)⟩
  have := Finset.card_le_card sub
  have := h.high hv hu
  omega

end
end MultiplicationBudget.CutRanks
