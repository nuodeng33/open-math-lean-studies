module

public import ReverseBounds.Profile

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

variable {x y u v w : ℝ} {f g : ℝ → ℝ}

lemma Density.upper_pair (hf : Density v f) (hx : x ∈ Icc (0:ℝ) 1) (hv : v ≤ y-x) :
    2*overlap (strip y x) f ≤ max (v-(y+x-2)) 0 := by
  rw [overlap,←integral_const_mul,←band_length]
  apply integral_mono (((strip_density y hx).product f hf.integrable).const_mul _)
    (band_integrable ..)
  intro t
  change 2 * (strip y x t * f t) ≤ band (y+x-2) v t
  rcases le_or_gt t v with ht|ht
  · rcases le_or_gt t (y+x-2) with he|he
    · rw [strip_early hx.2 he,zero_mul,mul_zero]
      exact (band_bounds ..).1
    rw [band_one he ht]
    have h := mul_le_mul_of_nonneg_right (strip_half (ht.trans hv)) (hf.bounds t).1
    linarith [h,(hf.bounds t).2]
  rw [hf.late ht,mul_zero,mul_zero]
  exact (band_bounds ..).1

lemma remote_pair (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hw : y ≤ w-u) :
    overlap (strip y x) (strip w u) ≤ 1/2 := by
  unfold overlap
  rw [show (fun t => strip y x t * strip w u t) =
    (fun t => strip w u t * strip y x t) by funext t;rw [mul_comm]]
  exact (strip_density y hx).earlier hu hw

lemma near_pair (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hw : y < w) (he : w-u ≤ y) :
    2*overlap (strip y x) (strip w u) ≤ 1-(w-y)+x := by
  have hi := strip_integrable w u
  have h : 2*overlap (strip y x) (strip w u) ≤
      ∫ t, strip w u t - band y w t + band (y-x) y t := by
    rw [overlap,←integral_const_mul]
    apply integral_mono (((strip_density y hx).product _ hi).const_mul _)
      ((hi.sub (band_integrable ..)).add (band_integrable ..))
    intro t
    change 2*(strip y x t * strip w u t) ≤ strip w u t - band y w t + band (y-x) y t
    rcases le_or_gt t y with hy|hy
    · rw [band_zero (Or.inl hy),sub_zero,strip]
      have h₁ := mul_le_of_le_one_left (strip_bounds w u t).1 (band_bounds (y+x-2) y t).2
      have h₂ := mul_le_of_le_one_right (band_bounds (y-x) y t).1 (strip_bounds w u t).2
      linarith only [h₁,h₂]
    rw [strip_late x hy,zero_mul,mul_zero,band_zero (Or.inr hy : t ≤ y-x ∨ y < t),add_zero]
    rcases le_or_gt t w with ht|ht
    · rw [strip_one hu.2 (he.trans_lt hy) ht,band_one hy ht];norm_num
    rw [strip_late u ht,band_zero (Or.inr ht)];norm_num
  rw [integral_add (f := fun t => strip w u t - band y w t) (hi.sub (band_integrable ..)) (band_integrable ..),
    integral_sub hi (band_integrable ..),strip_mass _ hu,band_area hw.le,
    band_area (show y-x ≤ y by linarith [hx.1])] at h
  linarith only [h]

theorem paired (hx : x ∈ Icc (0:ℝ) 1) (hf : Density v f) (hg : Density w g)
    (hv : v ≤ y-x) (hw : y < w) (hgap : v+1 ≤ w) :
    overlap (strip y x) f + overlap (strip y x) g ≤ 1 := by
  have h₀ := hf.earlier hx hv
  rcases hg with rfl|⟨u,hu,rfl⟩
  · simpa [overlap] using (show overlap (strip y x) f ≤ 1 by linarith)
  rcases le_or_gt y (w-u) with far|near
  · linarith only [h₀,remote_pair hx hu far]
  have bound : max (v-(y+x-2)) 0 ≤ 1-x+(w-y) := by
    apply max_le <;> linarith [hx.2]
  linarith only [(hf.upper_pair hx hv).trans bound,near_pair hx hu hw near.le]

end
end MultiplicationBudget.ReverseBounds
