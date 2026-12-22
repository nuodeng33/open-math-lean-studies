module

public import StructureCompetition.PencilSelection.PairAlign

/-!
# The centered second space is the full quartic space with row three absent

PAIR-OBSTRUCTION.md §§1–2. A centered monic quartic still
allows independent quadratic and linear terms. No quartic operand
is silently set equal to the original generator.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {p : ℝ[X]} {n : ℕ}

theorem monicAt_span (V : Reg) (hp : p.natDegree = n) (hn : 0 < n) :
    augment V p = augment V (monicAt n p) := by
  have hx : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hp; omega
  have hh : p.coeff n ≠ 0 := by rw [← hp,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hx
  rw [augment,augment,monicAt,← smul_eq_C_mul,
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hh))]

theorem first_of_degree (h : p.natDegree ≤ 2) : p ∈ first := by
  rw [p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,pow_zero,pow_one]
  exact first.add_mem (first.add_mem (mul_C_mem _ (old_mem initial_one))
    (mul_C_mem _ (old_mem initial_X))) (mul_C_mem _ (new_mem _ _))

theorem aligned_one : alignedRows 1 0 = early := by
  apply le_antisymm
  · intro f hf
    obtain ⟨hd,he⟩ := aligned_iff.mp hf
    have h₃ : f.coeff 3 = 0 := by simpa only [mul_zero,zero_mul] using he
    rw [f.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,h₃,C_0,zero_mul,add_zero]
    exact early.add_mem (early.add_mem (early.add_mem (mul_C_mem _ early_one)
      (mul_C_mem _ early_X)) (mul_C_mem _ early_X2)) (mul_C_mem _ early_X4)
  apply augment_le (aligned_lower (program_degree program_first) (by decide))
  rw [aligned_iff]
  norm_num [coeff_X_pow]

theorem FastFour.first_eq (S : FastFour V) : S.first = StructureCompetition.PencilSelection.first := by
  have h := S.L.rise
  have he : 2 < S.L.height := h
  have hm := S.L.sum
  have hf : bounded S.first 2 := S.L.old
  have hex : ∃ p ∈ S.first, p.natDegree = 2 := by
    have hl := hf _ S.L.left
    have hr := hf _ S.L.right
    by_cases hn : S.L.p.natDegree = 2
    · exact ⟨_,S.L.left,hn⟩
    exact ⟨_,S.L.right,by omega⟩
  obtain ⟨p,hp,hd⟩ := hex
  have hu : augment initial p ≤ S.first := augment_le (program_contains S.start) hp
  have := program_finite S.start
  have hl := Submodule.finrank_mono hu
  have hd' : p ∉ initial := above_bound bounded_initial (by omega)
  rw [rank_augment hd',rank_initial] at hl
  exact Submodule.eq_of_le_of_finrank_le (fun _ h => first_of_degree (hf _ h))
    ((program_dimension program_first).trans hl)

theorem FastFour.second_eq (S : FastFour V) (hl : S.L.height = 4) (hz : S.slope = 0) :
    S.second = early := by
  have hs := S.second_aligned hl
  rw [hz,aligned_one] at hs
  have he : S.L.gen ∉ S.first := above_bound S.L.old
    (show 2 < S.L.gen.natDegree from S.L.rise)
  have ht := S.L.last
  change S.second = augment S.first S.L.gen at ht
  have := program_finite S.start
  have hd : finrank ℝ S.first = 3 := by
    have hx : (X^2 : ℝ[X]) ∉ initial := above_bound bounded_initial (by simp)
    rw [S.first_eq,StructureCompetition.PencilSelection.first,rank_augment hx,rank_initial]
  exact Submodule.eq_of_le_of_finrank_le hs
    (by rw [rank_early,congrArg (fun Z : Reg => finrank ℝ Z) ht,rank_augment he,hd])

end
end StructureCompetition.PencilSelection
