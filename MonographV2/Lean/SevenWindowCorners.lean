import Mathlib.Tactic
open Set
namespace ChapterSixVolume
noncomputable section

/-- Four corners exactly bound the product of two interval variables.
This is the real justification for original adjoint_bounds.window
rho and signed row40 min/max values. -/
theorem corner_product_bounds {x y a b c d : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc c d) :
    x*y∈Icc (min (min (a*c) (a*d)) (min (b*c) (b*d)))
      (max (max (a*c) (a*d)) (max (b*c) (b*d))) := by
  rcases hx with ⟨hax,hxb⟩
  rcases hy with ⟨hcy,hyd⟩
  have ha : min (a*c) (a*d)≤a*y ∧ a*y≤max (a*c) (a*d) := by
    by_cases h : 0≤a
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hcy h),
       (mul_le_mul_of_nonneg_left hyd h).trans (le_max_right _ _)⟩
    · have h0 := le_of_not_ge h
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyd h0),
        (mul_le_mul_of_nonpos_left hcy h0).trans (le_max_left _ _)⟩
  have hb : min (b*c) (b*d)≤b*y ∧ b*y≤max (b*c) (b*d) := by
    by_cases h : 0≤b
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hcy h),
       (mul_le_mul_of_nonneg_left hyd h).trans (le_max_right _ _)⟩
    · have h0 := le_of_not_ge h
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyd h0),
        (mul_le_mul_of_nonpos_left hcy h0).trans (le_max_left _ _)⟩
  by_cases h : 0≤y
  · exact ⟨(min_le_left _ _).trans (ha.1.trans (mul_le_mul_of_nonneg_right hax h)),
      (mul_le_mul_of_nonneg_right hxb h).trans (hb.2.trans (le_max_right _ _))⟩
  · have h0 := le_of_not_ge h
    exact ⟨(min_le_right _ _).trans (hb.1.trans (mul_le_mul_of_nonpos_right hxb h0)),
      (mul_le_mul_of_nonpos_right hax h0).trans (ha.2.trans (le_max_left _ _))⟩

/-- Each normalized coordinate's required radius can be constructed from
the exact minimum and maximum, rather than taking an externally claimed
interval as a premise. -/
theorem midpoint_enclosure {x l u : ℝ} (hx : x∈Icc l u) :
    |x-(l+u)/2|≤(u-l)/2 := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]

/-- The translated row40 formula used by the updated 10 rectangles.
Unlike absolute-value propagation, the signed interval includes the
fixed translation's +231r² term and the one-sided -231δ² term. -/
theorem row40_window {raw lo hi delta h r : ℝ}
    (hraw : raw∈Icc lo hi) (hd : |delta|≤h) :
    |(raw-231*delta^2+231*r^2)-
       ((lo+hi-231*h^2)/2+231*r^2)| ≤
       (hi-lo+231*h^2)/2 := by
  have h0 : 0≤h := (abs_nonneg _).trans hd
  have hh : delta^2≤h^2 := by
    rw [←sq_abs delta]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [abs_le]
  constructor <;> nlinarith [hraw.1,hraw.2,sq_nonneg delta]

/-- Exact fixed-translation bound on a scalar parameter whose endpoint
subinterval is contained in the original box. The reference midpoint
r is deliberately not recomputed on endpoint slices. -/
theorem fixed_translation_abs {rho l u r : ℝ} (h : rho∈Icc l u) :
    |rho-r|≤max |l-r| |u-r| := by
  rw [abs_le]
  have h1 := neg_abs_le (l-r)
  have h2 := le_abs_self (u-r)
  constructor
  · linarith [h.1,le_max_left |l-r| |u-r|]
  · linarith [h.2,le_max_right |l-r| |u-r|]

#print axioms corner_product_bounds
#print axioms row40_window
#print axioms fixed_translation_abs
end
end ChapterSixVolume
