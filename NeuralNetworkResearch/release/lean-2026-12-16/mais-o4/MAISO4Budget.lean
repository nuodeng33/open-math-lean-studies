import MAISO4Reduction
/-! # A cancelling null-coordinate budget
All allowances in this module are measured in millionths of squared loss.
The asymmetric per-row allowance has *exactly* the target total for every
unit null vector. A single row estimate controls all three at once. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

def allowed (t x y : ℝ) := 272/3 + 4180 * (1-3*t)*t*x*y
def basic (r w : ℝ) := 88 + 4180 * r * (1-r)^2 * (1-3*r) * w*(1-w)

theorem cancel (h : t + x + y = 1) : allowed t x y + allowed x y t + allowed y t x = 272 := by
  unfold allowed
  linear_combination -12540*t*x*y*h

theorem hinge_weight (h : 0 ≤ r) (hu : r ≤ 1) :
    (1-3*r)^2 * (r*(1-r)^3) ≤ 4/81 := by
  rcases le_total r (1/3) with hl|hh
  · have h1 : (1-r)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1-3*r)^2*r ≤ 4/81 := by
      nlinarith only [mul_nonneg (sq_nonneg (9*r-1)) (show 0 ≤ 4-9*r by linarith)]
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) h1).trans h2
  · have h1 : ((3*r-1)*(1-r))^2 ≤ (1/3:ℝ)^2 := by
      apply sq_le_sq'
      · nlinarith [mul_nonneg (show 0 ≤ 3*r-1 by linarith) (sub_nonneg.mpr hu)]
      · nlinarith [sq_nonneg (3*r-2)]
    have h2 : r*(1-r) ≤ 1/4 := by nlinarith [sq_nonneg (2*r-1)]
    have h3 := mul_le_mul h1 h2 (mul_nonneg h (sub_nonneg.mpr hu)) (by norm_num)
    nlinarith only [h3]

theorem fourth_term (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 1) :
    |r*(1-r)^2 - t*(1-t)^2| ≤ r-t := by
  have hl : -1 ≤ 1-2*r-2*t+r^2+r*t+t^2 := by
    nlinarith [sq_nonneg (r-1),sq_nonneg (t-1),mul_nonneg (ht.trans htr) ht]
  have hu : 1-2*r-2*t+r^2+r*t+t^2 ≤ 1 := by
    nlinarith [mul_nonneg (ht.trans htr) (sub_nonneg.mpr hr),
      mul_nonneg ht (sub_nonneg.mpr (htr.trans hr)),mul_nonneg ht (sub_nonneg.mpr hr)]
  rw [show r*(1-r)^2 - t*(1-t)^2 = (r-t)*(1-2*r-2*t+r^2+r*t+t^2) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr htr)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr htr) (abs_le.mpr ⟨hl,hu⟩)

theorem angular_penalty (hr : 0 ≤ r) (hr1 : r ≤ 1) (hD : 0 ≤ D)
    (hz : z^2 ≤ r*(1-r)^3*D) :
    4180 * |1-3*r| * |z| ≤ 81000*D + 8/3 := by
  have h : (4180 * |1-3*r| * |z|)^2 ≤ 4180^2 * ((4/81)*D) := by
    rw [mul_pow,mul_pow,sq_abs,sq_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hinge_weight hr hr1) hD
  have hu : 4180^2*((4/81)*D) ≤ (81000*D + 8/3)^2 := by
    nlinarith only [sq_nonneg (81000*D-8/3),hD]
  exact le_of_sq_le_sq (h.trans hu) (by positivity)
#print axioms angular_penalty
#print axioms cancel

end
end MAIS.O4.Dense
