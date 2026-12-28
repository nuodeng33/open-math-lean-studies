module

public import Specialization.Keep

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule BudgetAsymptotics.Circuit

variable {K : Type} [Field K] {O : ValuationSubring K} {V : Space K}
  {D : Finset ℕ} {v : ℕ → K[X]} {i j : ℕ} {p q : K[X]}

theorem normalize_some (O : ValuationSubring K) (nz : p ≠ 0) :
    ∃ i, p.coeff i ≠ 0 ∧ Degree O (normalize p i) i := by
  have ex : ∃ i : p.support, coordinates p.support p i ≠ 0 :=
    ⟨⟨p.natDegree,natDegree_mem_support_of_ne_zero nz⟩,by
      rw [coordinates,coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz⟩
  obtain ⟨i,lead⟩ := leading O ex
  have hit : p.coeff i.val ≠ 0 := lead.nz
  refine ⟨i.val,hit,?_,?_,?_⟩
  · intro j
    rw [coeff_normalize]
    by_cases hj : j ∈ p.support
    · exact lead.integral ⟨j,hj⟩
    rw [notMem_support_iff.mp hj,zero_div];exact O.zero_mem
  · intro j lt
    rw [coeff_normalize]
    by_cases hj : j ∈ p.support
    · exact lead.small ⟨j,hj⟩ lt
    rw [notMem_support_iff.mp hj,zero_div];exact O.nonunits.zero_mem
  rw [coeff_normalize,div_self hit]
  exact unit_survives O

variable [CharZero K] {S : Directions K}

lemma StableRows.assemble (h : StableRows S D v) (hp : Still S p) :
    Still S (Specialization.assemble D v p.coeff) := by
  intro d hd
  rw [Specialization.assemble,vary_sum]
  exact Finset.sum_eq_zero fun j hj => ((h j hj).scale (hp.coeff j)) _ hd

structure Next (O : ValuationSubring K) (S : Directions K) (V : Space K)
    (p : K[X]) (D : Finset ℕ) (j : ℕ) (q : K[X]) : Prop where
  new : j ∉ D
  unit : q.coeff j = 1
  erased : ∀ i ∈ D, q.coeff i = 0
  mem : q ∈ adjoin V p
  reduced : Degree O q j
  still : Still S q

lemma Table.next (tab : Table O V D v) (h : StableRows S D v) (hp : Still S p)
    (fresh : p ∉ V) : ∃ j q, Next O S V p D j q := by
  let u := assemble D v p.coeff
  have inOld := tab.assembled p.coeff
  have nz : p-u ≠ 0 := fun he => fresh ((sub_eq_zero.mp he).symm ▸ inOld)
  have zero (i) (hi : i ∈ D) : (p-u).coeff i = 0 := by
    rw [coeff_sub,tab.readback _ hi,sub_self]
  obtain ⟨j,hit,degree⟩ := normalize_some O nz
  refine ⟨j,normalize (p-u) j,fun hj => hit (zero j hj),?_,?_,?_,degree,
    (hp.sub (h.assemble hp)).normal _⟩
  · rw [coeff_normalize,div_self hit]
  · intro i hi
    rw [coeff_normalize,zero _ hi,zero_div]
  exact (adjoin V p).smul_mem _ ((adjoin V p).sub_mem (new_mem _ _) (old_mem inOld))

end
end MultiplicationBudget.Specialization
