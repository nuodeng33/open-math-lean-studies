import WeightedCoverage

/-! Centered monic coefficient boxes as written in Chapter 6. -/
open Set MeasureTheory Polynomial MultiplicationBudget
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

def centeredRowsBox (r : ℕ) (L : ℝ) : Set (Fin (r-1) → ℝ) :=
  {x | ∀ i, |x i| ≤ L^(r - i.val)}

theorem centeredRowsBox_one (r : ℕ) :
    centeredRowsBox r 1 = {x : Fin (r-1) → ℝ | ∀ i, |x i| ≤ 1} := by
  simp only [centeredRowsBox, one_pow]

theorem centeredRowsBox_image (r : ℕ) (L : ℝ) (hL : 0 < L) :
    weightedRows r L '' centeredRowsBox r 1 = centeredRowsBox r L := by
  let d : Fin (r-1) → ℝ := fun i => L ^ (r - i.val)
  have hd (i) : 0 < d i := pow_pos hL _
  change coeffDilation d '' centeredRowsBox r 1 = _
  rw [centeredRowsBox_one, dilation_img_eq d (fun i => (hd i).ne')]
  ext x
  change (∀ i, |(d i)⁻¹ * x i| ≤ 1) ↔ ∀ i, |x i| ≤ d i
  refine forall_congr' fun i => ?_
  rw [inv_mul_eq_div, abs_div, abs_of_pos (hd i)]
  exact div_le_one (hd i)

theorem centeredRowsBox_fraction (r m : ℕ) (L : ℝ) (hL : 0 < L) :
    coverageFraction r m (centeredRowsBox r L) =
    coverageFraction r m (centeredRowsBox r 1) := by
  rw [← centeredRowsBox_image r L hL, coverageFraction_dilate r m L hL]

theorem all_scales_iff_unit (r m : ℕ) (c : ℝ) :
    (∀ L : ℝ, 0 < L → c < (coverageFraction r m (centeredRowsBox r L)).toReal) ↔
    c < (coverageFraction r m (centeredRowsBox r 1)).toReal := by
  refine ⟨fun h => h 1 one_pos, fun h L hL => ?_⟩
  rw [centeredRowsBox_fraction r m L hL]
  exact h

#print axioms centeredRowsBox_image
#print axioms centeredRowsBox_fraction
#print axioms all_scales_iff_unit
end
end ChapterSixVolume
