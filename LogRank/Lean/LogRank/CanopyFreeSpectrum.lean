module

public import LogRank.CanopySplitSpectrum

/-! The top band is zero whenever the available mass is below one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Matrix Real Angle Moment
open scoped Classical

open StatePick HalveFlow CanopySplit

variable {L I : Type} [Fintype L] [Fintype I] {T : Matrix I L ℝ} {a b : ℝ}

theorem top_alternative (A : Matrix L L ℝ) (he : Aᵀ = A) (hi : A * A = A) :
    A = 0 ∨ 1 ≤ mass A := by
  by_cases h : A = 0
  · exact Or.inl h
  right
  have hh : A.rank ≠ 0 := by
    intro h₀
    rw [← Matrix.finrank_span_range_col,Submodule.finrank_eq_zero] at h₀
    apply h
    ext i j
    have hc : A.col j ∈ Submodule.span ℝ (Set.range A.col) := Submodule.subset_span ⟨j,rfl⟩
    rw [h₀,Submodule.mem_bot] at hc
    exact congrFun hc i
  rw [mass,he,hi,OrthogonalBound.trace _ hi]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh

theorem special_spectrum (T : Matrix I L ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ A B P D, (A = 0 ∨ 1 ≤ mass A) ∧ Decomp T a b A B P D := by
  let W := StatePick.see (gram_psd T)
  let f := fun i => high a (W.d i)
  let g := fun i => middle a b (W.d i)
  let l := fun i => low a b (W.d i)
  let t := fun i => weight b (W.d i)
  have hid : band W g * band W g = band W g :=
    band_square W g fun _ => middle_idem _ _ _
  have ht : band W f * band W f = band W f := by
    apply band_square
    intro i
    unfold f high
    split <;> norm_num
  refine ⟨band W f,band W t,band W g,band W l,
    top_alternative _ (band_symm W f) ht,
    band_short W f (fun _ => high_short _ _),band_short W t ?_,?_,?_,
    band_sum W f g l (fun _ => partition _ _ _),?_,hid,?_,?_⟩
  · intro i
    exact (weight_sq hb (W.nn i)).trans_le (min_le_left _ _)
  · rw [band_mass,← eig_sum W,Finset.sum_div]
    exact sum_le_sum fun i _ => high_charge ha (W.nn i)
  · rw [band_mass,← eig_sum W,Finset.sum_mul]
    exact sum_le_sum fun i _ => weight_charge hb (W.nn i)
  · have he : (band W g).trace = mass (band W g) := by
      rw [mass,band_symm,hid]
    rw [← OrthogonalBound.trace _ hid,he,band_mass,← eig_sum W,Finset.sum_mul]
    exact sum_le_sum fun i _ => middle_charge a hb (W.nn i)
  · intro v
    rw [band_gram,band_test,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (middle_ray _ _ _) (sq_nonneg _)
  intro v
  rw [band_test,band_gram,band_test,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm b,← mul_add]
  exact mul_le_mul_of_nonneg_left (joined a hb (W.nn i)) (sq_nonneg _)

end LogRank.CanopyFree
