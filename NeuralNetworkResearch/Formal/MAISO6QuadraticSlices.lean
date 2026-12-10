import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Quadratic slice bounds for the O6 convolution argument

Two diagonal directions detect the mixed coefficient of a quadratic.
Completing the square gives a uniform volume bound for its sublevel windows.
-/

open MeasureTheory Set

namespace MAIS.O6QuadraticSlices

theorem diagonalCoefficient (a b d : ℝ) :
    2 * |d| ≤ max |a + b + 2 * d| |a + b - 2 * d| := by
  have hidentity : (a + b + 2 * d) + -(a + b - 2 * d) = 4 * d := by ring
  have h := abs_add_le (a + b + 2 * d) (-(a + b - 2 * d))
  rw [hidentity, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
  linarith [le_max_left |a + b + 2 * d| |a + b - 2 * d|,
    le_max_right |a + b + 2 * d| |a + b - 2 * d|]

theorem diagonalRestriction (a b d e f g s t σ : ℝ) (hσ : σ ^ 2 = 1) :
    a * t ^ 2 + b * (s + σ * t) ^ 2 + 2 * d * t * (s + σ * t) +
        e * t + f * (s + σ * t) + g =
      (a + b + 2 * σ * d) * t ^ 2 +
        (2 * b * s * σ + 2 * d * s + e + f * σ) * t + (b * s ^ 2 + f * s + g) := by
  linear_combination (b * t ^ 2) * hσ

/-- A symmetric outer product with diagonal left and right blocks has at
most one nonzero entry in the cross block. -/
theorem outerProduct_cross_support {I J : Type*} (r : ℝ) (x : I → ℝ) (y : J → ℝ)
    (a : I) (b : J) (hentry : r * x a * y b ≠ 0)
    (hleft : ∀ i j, i ≠ j → r * x i * x j = 0)
    (hright : ∀ i j, i ≠ j → r * y i * y j = 0) :
    ∀ i j, i ≠ a ∨ j ≠ b → r * x i * y j = 0 := by
  have hr : r ≠ 0 := by
    intro h
    simp [h] at hentry
  have hx : x a ≠ 0 := by
    intro h
    simp [h] at hentry
  have hy : y b ≠ 0 := by
    intro h
    simp [h] at hentry
  intro i j hij
  rcases hij with hi | hj
  · have hzero := (mul_eq_zero.mp (hleft a i (Ne.symm hi))).resolve_left (mul_ne_zero hr hx)
    simp [hzero]
  · have hzero := (mul_eq_zero.mp (hright b j (Ne.symm hj))).resolve_left (mul_ne_zero hr hy)
    simp [hzero]

/-- In the linear compression test at a singleton phase, the off-diagonal
block constraints force the cross block to vanish away from the singleton. -/
theorem compression_cross_support {I J : Type*} (l x : I → ℝ) (r y : J → ℝ)
    (a : I) (b : J) (ha : l a ≠ 0) (hb : r b ≠ 0)
    (hl : ∀ i, i ≠ a → l i = 0) (hr : ∀ j, j ≠ b → r j = 0)
    (hleft : ∀ i j, i ≠ j → l i * x j + x i * l j = 0)
    (hright : ∀ i j, i ≠ j → r i * y j + y i * r j = 0) :
    ∀ i j, i ≠ a ∨ j ≠ b → l i * y j + x i * r j = 0 := by
  intro i j hij
  rcases hij with hi | hj
  · have hx := hleft a i (Ne.symm hi)
    simp only [hl i hi, mul_zero, add_zero] at hx
    have hzero := (mul_eq_zero.mp hx).resolve_left ha
    simp [hl i hi, hzero]
  · have hy := hright b j (Ne.symm hj)
    simp only [hr j hj, mul_zero, add_zero] at hy
    have hzero := (mul_eq_zero.mp hy).resolve_left hb
    simp [hr j hj, hzero]

theorem squareWindow_volume_le (h δ : ℝ) (hδ : 0 ≤ δ) :
    volume {x : ℝ | |x ^ 2 - h| ≤ δ} ≤ ENNReal.ofReal (2 * Real.sqrt (2 * δ)) := by
  by_cases hh : h ≤ δ
  · have hs : 0 ≤ Real.sqrt (2 * δ) := Real.sqrt_nonneg _
    have hsub : {x : ℝ | |x ^ 2 - h| ≤ δ} ⊆ Icc (-Real.sqrt (2 * δ)) (Real.sqrt (2 * δ)) := by
      intro x hx
      change |x ^ 2 - h| ≤ δ at hx
      have hupper := (abs_le.mp hx).2
      apply abs_le.mp (abs_le_of_sq_le_sq ?_ hs)
      rw [Real.sq_sqrt (by positivity)]
      linarith
    calc
      _ ≤ volume (Icc (-Real.sqrt (2 * δ)) (Real.sqrt (2 * δ))) := measure_mono hsub
      _ = _ := by rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  · have hlo : 0 ≤ h - δ := by linarith
    have hhi : 0 ≤ h + δ := by linarith
    let low := Real.sqrt (h - δ)
    let high := Real.sqrt (h + δ)
    have hl : 0 ≤ low := Real.sqrt_nonneg _
    have hh' : 0 ≤ high := Real.sqrt_nonneg _
    have horder : low ≤ high := Real.sqrt_le_sqrt (by linarith)
    have hlowSq : low ^ 2 = h - δ := Real.sq_sqrt hlo
    have hhighSq : high ^ 2 = h + δ := Real.sq_sqrt hhi
    have hsub : {x : ℝ | |x ^ 2 - h| ≤ δ} ⊆ Icc (-high) (-low) ∪ Icc low high := by
      intro x hx
      change |x ^ 2 - h| ≤ δ at hx
      obtain ⟨hxlow,hxhigh⟩ := abs_le.mp hx
      have habs_hi : |x| ≤ high := abs_le_of_sq_le_sq (by linarith) hh'
      have habs_lo : low ≤ |x| := by
        by_contra hn
        have hlt : |x| < low := lt_of_not_ge hn
        have hs : |x| ^ 2 < low ^ 2 := by
          simpa [pow_two] using mul_self_lt_mul_self (abs_nonneg x) hlt
        rw [sq_abs, hlowSq] at hs
        linarith
      by_cases hxsign : 0 ≤ x
      · exact Or.inr ⟨by simpa [abs_of_nonneg hxsign] using habs_lo,
          by simpa [abs_of_nonneg hxsign] using habs_hi⟩
      · have hn : x ≤ 0 := le_of_not_ge hxsign
        rw [abs_of_nonpos hn] at habs_lo habs_hi
        exact Or.inl ⟨by linarith, by linarith⟩
    have hdiff : high - low ≤ Real.sqrt (2 * δ) := by
      have hdiffSq : (high - low) ^ 2 ≤ (Real.sqrt (2 * δ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [mul_nonneg hl (sub_nonneg.mpr horder)]
      exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hdiffSq (Real.sqrt_nonneg _))
    calc
      _ ≤ volume (Icc (-high) (-low) ∪ Icc low high) := measure_mono hsub
      _ ≤ volume (Icc (-high) (-low)) + volume (Icc low high) := measure_union_le _ _
      _ = ENNReal.ofReal (2 * (high - low)) := by
        rw [Real.volume_Icc, Real.volume_Icc, neg_sub_neg,
          ← ENNReal.ofReal_add (sub_nonneg.mpr horder) (sub_nonneg.mpr horder), ← two_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem quadraticWindow_volume_le {a b c δ : ℝ} (ha : a ≠ 0) (hδ : 0 ≤ δ) :
    volume {t : ℝ | |a * t ^ 2 + b * t + c| ≤ δ} ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * (δ / |a|))) := by
  let u := b / (2 * a)
  let h := u ^ 2 - c / a
  have hpoly (t : ℝ) : a * t ^ 2 + b * t + c = a * ((t + u) ^ 2 - h) := by
    dsimp [h, u]
    field_simp
    ring
  have hset : {t : ℝ | |a * t ^ 2 + b * t + c| ≤ δ} =
      (fun t : ℝ => t + u) ⁻¹' {x : ℝ | |x ^ 2 - h| ≤ δ / |a|} := by
    ext t
    change |a * t ^ 2 + b * t + c| ≤ δ ↔ |(t + u) ^ 2 - h| ≤ δ / |a|
    rw [hpoly, abs_mul, le_div_iff₀ (abs_pos.mpr ha), mul_comm]
  rw [hset, measure_preimage_add_right]
  exact squareWindow_volume_le h _ (div_nonneg hδ (abs_nonneg a))

/-- Exact length of a slice of a translated product level band. -/
theorem productWindow_slice_volume {x c δ : ℝ} (hx : x ≠ 0) :
    volume {y : ℝ | |x * y + c| ≤ δ} = ENNReal.ofReal (2 * δ / |x|) := by
  have positive {a d : ℝ} (ha : 0 < a) :
      volume {y : ℝ | |a * y + d| ≤ δ} = ENNReal.ofReal (2 * δ / a) := by
    have hset : {y : ℝ | |a * y + d| ≤ δ} = Icc ((-δ - d) / a) ((δ - d) / a) := by
      ext y
      change |a * y + d| ≤ δ ↔ y ∈ Icc ((-δ - d) / a) ((δ - d) / a)
      rw [abs_le, mem_Icc, div_le_iff₀ ha, le_div_iff₀ ha]
      constructor <;> rintro ⟨hlo,hhi⟩ <;> constructor <;> linarith
    rw [hset, Real.volume_Icc, ← sub_div]
    congr 2
    ring
  rcases lt_or_gt_of_ne hx with hn | hp
  · have hset : {y : ℝ | |x * y + c| ≤ δ} = {y : ℝ | |(-x) * y + (-c)| ≤ δ} := by
      ext y
      have heq : (-x) * y + (-c) = -(x * y + c) := by ring
      change |x * y + c| ≤ δ ↔ |(-x) * y + (-c)| ≤ δ
      rw [heq, abs_neg]
    rw [hset, abs_of_neg hn]
    exact positive (neg_pos.mpr hn)
  · rw [abs_of_pos hp]
    exact positive hp

#print axioms squareWindow_volume_le
#print axioms quadraticWindow_volume_le
#print axioms outerProduct_cross_support
#print axioms compression_cross_support
#print axioms productWindow_slice_volume

end MAIS.O6QuadraticSlices
