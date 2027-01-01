module

public import LogRank.CanopySplitGram

/-! Scalar prices for a three-part decomposition of one positive spectrum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopySplit

open Finset Matrix Real Angle Moment
open scoped Classical

def high (a t : ℝ) : ℝ := if a < t then 1 else 0

def middle (a b t : ℝ) : ℝ := if a < t then 0 else if 1 ≤ b*t then 1 else 0

def low (a b t : ℝ) : ℝ := if a < t then 0 else if 1 ≤ b*t then 0 else 1

def weight (b t : ℝ) := √(min 1 (b*t))

theorem high_short (a t : ℝ) : high a t ^ 2 ≤ 1 := by
  unfold high
  split <;> norm_num

theorem high_charge {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : high a t ^ 2 ≤ t / a := by
  unfold high
  split
  · simpa only [one_pow] using (one_le_div ha).mpr (by assumption : a < t).le
  · simpa using div_nonneg ht ha.le

theorem middle_idem (a b t : ℝ) : middle a b t * middle a b t = middle a b t := by
  unfold middle
  split_ifs <;> norm_num

theorem partition (a b t : ℝ) : high a t + (middle a b t + low a b t) = 1 := by
  unfold high middle low
  split_ifs <;> norm_num

theorem middle_ray (a b t : ℝ) :
    t * (middle a b t)^2 ≤ a * (middle a b t)^2 := by
  by_cases h : a < t
  · simp [middle,h]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg _)

theorem weight_sq {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (weight b t)^2 = min 1 (b*t) :=
  Real.sq_sqrt (le_min zero_le_one (mul_nonneg hb.le ht))

theorem weight_charge {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (weight b t)^2 ≤ t*b := by
  rw [weight_sq hb ht,mul_comm t b]
  exact min_le_right _ _

theorem joined (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (middle a b t)^2 + b * (t * (low a b t)^2) ≤ (weight b t)^2 := by
  rw [weight_sq hb ht]
  by_cases h : a < t
  · simpa only [middle,low,ite_eq_left h,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
      using le_min zero_le_one (mul_nonneg hb.le ht)
  by_cases u : 1 ≤ b*t
  · simp [middle,low,h,u]
  simp [middle,low,h,u,min_eq_right (le_of_not_ge u)]

theorem middle_charge (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (middle a b t)^2 ≤ t*b := by
  exact (le_add_of_nonneg_right (mul_nonneg hb.le (mul_nonneg ht (sq_nonneg _)))).trans
    ((joined a hb ht).trans (weight_charge hb ht))

end LogRank.CanopySplit
