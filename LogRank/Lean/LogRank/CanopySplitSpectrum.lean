module

public import LogRank.CanopySplitCut

/-! The upper band pays in dimension, the middle band in rank, and the bottom band in trace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopySplit

open Finset Matrix Real Angle Moment
open scoped Classical

open StatePick HalveFlow

variable {L I : Type} [Fintype L] [Fintype I] {T : Matrix I L ℝ} {a b : ℝ}

structure Decomp (T : Matrix I L ℝ) (a b : ℝ) (A B P D : Matrix L L ℝ) : Prop where
  shortA : Contractive A
  shortB : Contractive B
  priceA : mass A ≤ mass T / a
  priceB : mass B ≤ mass T * b
  sum : A + (P+D) = 1
  dim : (P.rank:ℝ) ≤ mass T * b
  pid : P * P = P
  middle : ∀ v, test T (P *ᵥ v) ≤ a * test P v
  lower : ∀ v, test P v + b * test T (D *ᵥ v) ≤ test B v

theorem spectrum (T : Matrix I L ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ A B P D, Decomp T a b A B P D := by
  let W := StatePick.see (gram_psd T)
  let f := fun i => high a (W.d i)
  let g := fun i => middle a b (W.d i)
  let l := fun i => low a b (W.d i)
  let t := fun i => weight b (W.d i)
  have hid : band W g * band W g = band W g :=
    band_square W g fun _ => middle_idem _ _ _
  refine ⟨band W f,band W t,band W g,band W l,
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

end LogRank.CanopySplit
