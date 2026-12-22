module

public import Specialization.Initial

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}
  {V U E : Space K} {X' Y : ℕ → K[X]} {D P : Finset ℕ} {r k l c : ℕ}

omit [CharZero K] in
lemma Table.rise (h : Table O V D X') {i : ℕ} (hi : i ∈ D) :
    Degree O (X' i) i :=
  ⟨h.integral _ hi,h.smaller _ hi,by
    rw [h.row _ hi _ hi,ite_eq_left rfl];exact unit_survives _⟩

omit [CharZero K] in
lemma monomial_degree (O : ValuationSubring K) (j : ℕ) :
    Degree O (X^j) j := by
  constructor
  · intro i
    rw [coeff_X_pow]
    split
    · exact O.one_mem
    exact O.zero_mem
  · intro i lt
    rw [coeff_X_pow]
    split
    · omega
    exact O.nonunits.zero_mem
  rw [coeff_X_pow,ite_eq_left rfl]
  exact unit_survives _

theorem overflow_rank (left : Table O V D X') (right : Table O U P Y) (r : ℕ) :
    (overflows r D P).card+(r+1) ≤ finrank K ↥(V*U ⊔ low K r) := by
  have a : Bound V D.card := ⟨left.finite,left.dim.le⟩
  have b : Bound U P.card := ⟨right.finite,right.dim.le⟩
  obtain ⟨F,w,tab⟩ := exists_table O (((a.mul b).sup (low_bound K r)).finite)
  have dis : Disjoint (overflows r D P) (Finset.range (r+1)) := by
    rw [Finset.disjoint_left]
    intro i hi hit
    have lt := (Finset.mem_filter.mp hi).2
    have := Finset.mem_range.mp hit
    omega
  rw [tab.dim,←Finset.card_range (r+1),←Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro j hj
  rcases Finset.mem_union.mp hj with large|small
  · obtain ⟨a',ha,b',hb,rfl⟩ := (sum_mem_iff j).mp (Finset.mem_filter.mp large).1
    exact tab.degree_mem (Submodule.mem_sup_left
      (mul_mem_mul (left.inside _ ha) (right.inside _ hb))) ((left.rise ha).mul (right.rise hb))
  exact tab.degree_mem (Submodule.mem_sup_right (mem_low.mpr (by
    rw [natDegree_X_pow];exact Nat.lt_succ_iff.mp (Finset.mem_range.mp small))))
    (monomial_degree O j)

omit [CharZero K] in
theorem multiplier_dimension (h : Cut k l r c V U E) :
    (k+2)*(2*l+1)+r+c ≤ (k+2)*finrank K U + totalCost (k+l) := by
  have rest : Bound E (finrank K E) := ⟨h.rest,le_rfl⟩
  have le := (((h.left.mul h.right.sharp).sup rest).mono h.image).le
  rw [low_dim] at le
  unfold totalCost
  linarith only [le,h.cost]

theorem specialized_cut (h : Cut k l r c V U E) (tab : Table O V D X') :
    ∃ P : Finset ℕ, (k+2)*(2*l+1)+r+c ≤ (k+2)*P.card + totalCost (k+l) ∧
      (overflows r D P).card+r+c ≤ totalCost (k+l) := by
  obtain ⟨P,w,hp⟩ := exists_table O h.right.finite
  have count := multiplier_dimension h
  rw [hp.dim] at count
  exact ⟨P,count,by have := overflow_rank tab hp r; have := h.combined; omega⟩

end
end MultiplicationBudget.Specialization
