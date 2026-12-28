module

public import LogRank.BarycenterFlow

/-! A relative estimate for one nonnegative product. The
one-sided loss is controlled by two entropy costs. Neither
input distribution has to be strictly positive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

def excess (x a : ℝ) := x*(log x - log a) - x + a

theorem excess_bound (hx : 0 ≤ u) (ha : 0 < a) :
    (√u-√a)^2 ≤ excess u a := by
  rcases hx.eq_or_lt with he|he
  · simp [← he,excess,sq_sqrt ha.le]
  have hh := Real.log_le_sub_one_of_pos
    (div_pos (Real.sqrt_pos_of_pos ha) (Real.sqrt_pos_of_pos he))
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt ha.le,Real.log_sqrt hx] at hh
  have ht := mul_le_mul_of_nonneg_left hh he.le
  have hz : u * (√a / √u - 1) = √u*√a-u := by
    rw [mul_sub,mul_one,← mul_div_assoc,sub_left_inj,div_eq_iff (by positivity)]
    rw [mul_assoc,mul_comm (√a) (√u),← mul_assoc,Real.mul_self_sqrt hx]
  rw [hz] at ht
  unfold excess
  nlinarith only [ht,sq_sqrt ha.le,sq_sqrt hx]

theorem root_id (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 2*b*(√u-√a)^2+2*a*(√v-√b)^2 + (u-a)*(v-b) := by
  have h (x y z t : ℝ) :
      2*t^2*(x-z)^2+2*z^2*(y-t)^2+(x^2-z^2)*(y^2-t^2) =
      (x*y-z*t)^2+(t*x+z*y-2*z*t)^2 := by ring
  have he := h (√u) (√v) (√a) (√b)
  rw [sq_sqrt hu,sq_sqrt hv,sq_sqrt ha,sq_sqrt hb] at he
  rw [he]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

def charge (a b : ℝ) := 2*(a*b)*(log a-log b)

theorem local_bill (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) :
    max (-(u-a)*(v-b)) 0 ≤ 2*b*excess u a + 2*a*excess v b := by
  have he := add_le_add (mul_le_mul_of_nonneg_left (excess_bound hu ha)
    (by positivity : 0 ≤ 2*b)) (mul_le_mul_of_nonneg_left (excess_bound hv hb)
    (by positivity : 0 ≤ 2*a))
  refine le_trans ?_ he
  rw [neg_mul]
  exact max_le (neg_le_iff_add_nonneg.mpr (root_id hu hv ha.le hb.le)) (by positivity)

theorem local_diff (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) :
    max (-(u-a)*(v-b)) 0 ≤ charge u b - charge a v
      - 2*(log a-log b)*(b*u-a*v) - 2*(b*u+a*v-2*a*b) := by
  apply (local_bill hu hv ha hb).trans_eq
  unfold excess charge
  ring

end LogRank.Saddle
