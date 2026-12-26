module

public import CutRanks.Ranks

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Module Submodule ReverseBounds BudgetAsymptotics.Circuit

variable {K : Type} [Field K] {V : Space K} {p : K[X]}
  {D P : Finset ℕ} {n : ℕ}

lemma pivot_unique (h : Pivots V D) (h' : Pivots V P) : D = P := by
  ext i
  exact (h i).trans (h' i).symm

lemma adjoin_rank [FiniteDimensional K V] (hp : p ∉ V) :
    finrank K ↥(adjoin V p) = finrank K V + 1 := by
  have nz : p ≠ 0 := fun e => hp (e ▸ V.zero_mem)
  have := (one_column p).finite
  have eq := finrank_sup_add_finrank_inf_eq V (span K {p})
  rw [(disjoint_span_singleton_of_notMem hp).eq_bot,finrank_bot,Nat.add_zero,
    finrank_span_singleton nz] at eq
  exact eq

lemma span_pivots (A : Finset K[X]) :
    ∃ D, Pivots (span K (A:Set K[X])) D ∧ D.card = finrank K ↥(span K (A:Set K[X])) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,span_empty,finrank_bot]
    refine ⟨∅,?_,rfl⟩
    intro j
    simp
  | @insert p A _ ih =>
    rw [Finset.coe_insert,span_insert,sup_comm]
    let V := span K (A:Set K[X])
    by_cases inside : p ∈ V
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr inside)]
      exact ih
    obtain ⟨D,piv,card⟩ := ih
    obtain ⟨v,_,fresh,_,hnew⟩ := piv.reduce inside
    have : FiniteDimensional K V := Module.Finite.span_of_finite K A.finite_toSet
    refine ⟨_,hnew,?_⟩
    rw [Finset.card_insert_of_notMem fresh,card]
    exact (adjoin_rank inside).symm

lemma finite_pivots (h : FiniteDimensional K V) :
    ∃ D, Pivots V D ∧ D.card = finrank K V := by
  obtain ⟨f,hf⟩ := finite_generators (V := V) h
  have H := span_pivots (Set.finite_range f).toFinset
  rwa [Set.Finite.coe_toFinset,←hf] at H

lemma pivot_card (h : Pivots V D) (hv : FiniteDimensional K V) :
    D.card = finrank K V := by
  obtain ⟨P,hp,eq⟩ := finite_pivots hv
  rwa [pivot_unique h hp]

lemma history_dim {b : ℕ} (h : History b n V) : finrank K V = n+2 := by
  induction h with
  | start => exact ((pivot_card (pivot_inputs _) (history_bound (History.start (b := b))).finite).symm.trans (by decide))
  | step old _ _ _ fresh ih =>
    have := (history_bound old).finite
    rw [adjoin_rank fresh,ih]

end
end MultiplicationBudget.CutRanks
