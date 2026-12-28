module

public import Specialization.Base

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

variable {K ι : Type} [Field K] [LinearOrder ι] [Fintype ι]
  {O : ValuationSubring K} {x : ι → K} {j : ι}

structure Leading (O : ValuationSubring K) (x : ι → K) (j : ι) : Prop where
  nz : x j ≠ 0
  integral : ∀ i, x i/x j ∈ O
  small : ∀ i, j < i → x i/x j ∈ O.nonunits

lemma leading_in_chart (nz : x j ≠ 0) (int : ∀ i, x i/x j ∈ O) :
    ∃ k, x k/x j ∉ O.nonunits ∧ Leading O x k := by
  classical
  let G := Finset.univ.filter (fun i => x i/x j ∉ O.nonunits)
  have mem : j ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [div_self nz];exact unit_survives O⟩
  let k := G.max' ⟨j,mem⟩
  have keep : x k/x j ∉ O.nonunits := (Finset.mem_filter.mp (G.max'_mem ⟨j,mem⟩)).2
  obtain ⟨ne,inv⟩ := unscale keep
  have kn : x k ≠ 0 := fun he => ne (by rw [he,zero_div])
  have ratio (i : ι) : x i/x k = (x k/x j)⁻¹*(x i/x j) := by field_simp
  refine ⟨k,keep,kn,?_,?_⟩
  · intro i
    rw [ratio]
    exact O.toSubring.mul_mem inv (int i)
  intro i high
  rw [ratio]
  apply small_mul inv
  by_contra bad
  exact high.not_ge (Finset.le_max' G i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩))

theorem leading (O : ValuationSubring K) (nz : ∃ j, x j ≠ 0) : ∃ j, Leading O x j := by
  obtain ⟨i,hi⟩ := nz
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (x j))
    ⟨i,Finset.mem_univ _⟩
  have pos : 0 < O.valuation (x j) := (O.valuation.pos_iff.mpr hi).trans_le
    (hj i (Finset.mem_univ _))
  have all (k : ι) : x k/x j ∈ O := by
    rw [←O.valuation_le_one_iff,Valuation.map_div,div_le_one₀ pos]
    exact hj k (Finset.mem_univ _)
  obtain ⟨k,_,hk⟩ := leading_in_chart (O.valuation.pos_iff.mp pos) all
  exact ⟨k,hk⟩

end
end MultiplicationBudget.Specialization
