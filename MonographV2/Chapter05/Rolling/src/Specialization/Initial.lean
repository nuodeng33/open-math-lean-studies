module

public import Specialization.Choice

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Variations.Route ReverseBounds BudgetAsymptotics.Circuit

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K} {V : Space K}
  {D : Finset ℕ} {i n b : ℕ} {P : Route K} {v : ℕ → K[X]}

lemma still_zero (p : K[X]) : Still ⊥ p := by
  intro d hd
  rw [Submodule.mem_bot] at hd
  ext j
  rw [coeff_vary,hd,coeff_zero]
  rfl

lemma span_table (O : ValuationSubring K) (A : Finset K[X]) :
    ∃ D v, Table O (span K (A:Set K[X])) D v := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,span_empty]
    exact ⟨∅,fun _ => 0,⟨inferInstance,by simp,by simp,by simp,by simp,by simp⟩⟩
  | @insert p A _ ih =>
    rw [Finset.coe_insert,span_insert,sup_comm]
    let V := span K (A:Set K[X])
    obtain ⟨D,v,tab⟩ := ih
    by_cases inside : p ∈ V
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr inside)]
      exact ⟨D,v,tab⟩
    obtain ⟨E,w,_,h,_⟩ := tab.enlarge (fun _ _ => still_zero _) inside (still_zero _)
    exact ⟨E,w,h⟩

theorem exists_table (O : ValuationSubring K) (h : FiniteDimensional K V) :
    ∃ D v, Table O V D v := by
  obtain ⟨f,hf⟩ := finite_generators h
  have hit := span_table O (Set.finite_range f).toFinset
  rwa [Set.Finite.coe_toFinset,←hf] at hit

omit [CharZero K] in
lemma Table.top_pivots (h : Table (⊤ : ValuationSubring K) V D v) : Pivots V D := by
  obtain ⟨E,piv,card⟩ := finite_pivots h.finite
  have sub : D ⊆ E := by
    intro j hj
    have nonzero : (v j).coeff j ≠ 0 := by rw [h.row _ hj _ hj,ite_eq_left rfl]; exact one_ne_zero
    have eq : (v j).natDegree = j := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero nonzero)
      intro k lt
      have mem := h.smaller _ hj k lt
      rw [ValuationSubring.mem_nonunits_iff_or] at mem
      exact mem.resolve_right fun ne => ne trivial
    exact eq ▸ piv.mem (h.inside _ hj) (fun e => nonzero (by rw [e,coeff_zero]))
  have eq := Finset.eq_of_subset_of_card_le sub (h.dim ▸ card.le)
  rwa [eq]

theorem original (h : P.Valid b n) (hi : i ≤ n) : Reached P i (P.old i) := by
  obtain ⟨D,v,tab⟩ := exists_table ⊤ (history_bound (h.history hi)).finite
  have eq := pivot_unique (h.pivots hi) tab.top_pivots
  rw [eq]
  refine ⟨⊤,v,tab,?_⟩
  intro x hx d hd
  apply tab.known (h.preserve hi hd (tab.inside _ hx))
  intro y hy
  rw [coeff_vary,tab.row _ hx _ hy]
  split <;> simp

end
end MultiplicationBudget.Specialization
