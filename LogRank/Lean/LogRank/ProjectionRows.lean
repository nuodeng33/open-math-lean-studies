module

public import LogRank.ProjectionTrace

/-! Rows with bounded squared projection length give a large
rectangle. Every column will be kept. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.OrthogonalBound

open Finset Matrix LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}

def table (f : X → Y → Bool) : Matrix X Y ℝ := Matrix.of fun x y => sign (f x y)

theorem table_rank (f : X → Y → Bool) : (table f).rank ≤ (bitMatrix f).rank+1 := by
  let N := Matrix.vecMulVec (fun _ : X => (1:ℝ)) (fun _ : Y => (1:ℝ))
  have hM : table f = (2:ℝ) • bitMatrix f - N := by
    ext x y
    cases h : f x y <;> norm_num [table,sign,N,h,vecMulVec]
  rw [hM]
  apply (rank_sub _ _).trans
  apply Nat.add_le_add _ (rank_vecMulVec_le _ _)
  rw [← Masking.space_rank,← Masking.space_rank (bitMatrix f)]
  apply ProductGrowth.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact (Masking.space (bitMatrix f)).smul_mem (2:ℝ)
    (show (bitMatrix f).col y ∈ Masking.space (bitMatrix f) from
      Submodule.subset_span (Set.mem_range_self _))

omit [Fintype Y] in
theorem good (z : X → ℝ) (hz : ∀ x, 0 ≤ z x) (B : ℕ)
    (hb : 0 < B) (he : 2*(∑ x, z x) ≤ (B:ℝ)^2) :
    ∃ S : Finset X, Fintype.card X ≤ 2*S.card ∧
      ∀ x ∈ S, (Fintype.card X:ℝ) * z x ≤ (B:ℝ)^2 := by
  classical
  let S := univ.filter fun x => (Fintype.card X:ℝ)*z x ≤ (B:ℝ)^2
  refine ⟨S,?_,fun x hx => (mem_filter.mp hx).2⟩
  have hh : ((univ \ S).card:ℝ)*(B:ℝ)^2 ≤
      Fintype.card X * ∑ x, z x := by
    rw [← nsmul_eq_mul,← sum_const,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ S))
      (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (hz x)))
    apply sum_le_sum
    intro x hx
    apply le_of_not_ge
    exact fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hl : (2:ℝ)*(univ \ S).card ≤ Fintype.card X := by
    apply le_of_mul_le_mul_right _ (show 0 < (B:ℝ)^2 by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]
  have hn : 2*(univ \ S).card ≤ Fintype.card X := by exact_mod_cast hl
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hn
  omega

end LogRank.OrthogonalBound
