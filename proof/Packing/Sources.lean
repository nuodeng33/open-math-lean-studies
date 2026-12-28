module

public import Packing.Groups

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open ReverseBounds

variable {K : Type} [Field K] [CharZero K] {P : Route K} {p : K[X]}
  {b n g s r i u B : ℕ} {z : ℝ}

omit [CharZero K] in
lemma count_old (valid : P.Valid b n) (hi : i ≤ n) :
    i ≤ ((P.old i).filter fun j => 4 ≤ j).card + 2 := by
  let S := (P.old i).filter fun j => 4 ≤ j
  have sub : P.old i ⊆ S ∪ Finset.range 4 := by
    intro j hj
    rcases lt_or_ge j 4 with low|high
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr low)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,high⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [valid.card hi,Finset.card_range] at this
  change i ≤ S.card+2
  omega

/-- A finite form of the source-group estimate. It uses the whole ledger
of the original program, so a prefix may be chosen after seeing its costs. -/
theorem sources (valid : P.Valid b n) (hi : i ≤ n) (hit : p ∈ P.V n)
    (ind : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (pos : 0 < g) (slot : 0 < s) (size : g+2 ≤ i) (pz : 0 ≤ z)
    (room : (totalCost n:ℝ)-r+n + z^2*(u*(B+2:ℝ)) <
      2*z*((i:ℝ)-2-g-u*s)) :
    ∃ f, Groups ((P.old i).filter fun j => 4 ≤ j) B g s u f := by
  obtain ⟨D,c,piv,led,pay⟩ := (valid.history (le_refl n)).readout hit ind
  have eq := pivot_unique (valid.pivots le_rfl) piv
  have count := count_old valid hi
  refine groups pos slot (by omega) ?_
  intro I sub A few covering
  have inc : I ⊆ D := by
    rw [←eq]
    exact (sub.trans (Finset.filter_subset ..)).trans (valid.subset hi le_rfl)
  have estimate := spatial_estimate led inc (fun _ hj => (Finset.mem_filter.mp (sub hj)).2) covering z
  have budget : (r:ℝ)+c ≤ totalCost n := by exact_mod_cast pay
  have term : z^2*((A.card:ℝ)*(B+2:ℝ)) ≤ z^2*((u:ℝ)*(B+2:ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast few)
      (by positivity)) (by positivity)
  by_contra! bad
  have le : i ≤ g+u*s+I.card+2 := by omega
  have real : (i:ℝ)-2-g-(u:ℝ)*s ≤ I.card := by
    have cast : (i:ℝ) ≤ g+(u:ℝ)*s+I.card+2 := by exact_mod_cast le
    linarith only [cast]
  linarith only [estimate,budget,term,room,mul_le_mul_of_nonneg_left real pz]

end
end MultiplicationBudget.Packing
