import MAISO4ScaleLimits
/-! # Sharp lower supporting inequalities for the singly-active row pieces -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

theorem contact_cubic {b y w : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) :
    0 ≤ relu w ^ 3 -3*b^2*y*w+b^3*(y+y^2) := by
  let z := relu w
  have hw : 0 ≤ z := le_max_left _ _
  have hzw : w ≤ z := le_max_right _ _
  have he : 0 ≤ z^3 - 3*b^2*y*z + b^3*(y+y^2) := by
    rcases le_total (3*z) b with hz|hz
    · linarith only [show 0 ≤ z^3 by positivity,show 0 ≤ b^3*y^2 by positivity,
        mul_le_mul_of_nonneg_left hz (show 0 ≤ b^2*y by positivity)]
    · linarith only [mul_nonneg hb (sq_nonneg (2*y*b-3*z+b)),
        mul_nonneg (show 0 ≤ 4*z-b by linarith) (sq_nonneg (z-b))]
  unfold z at he hzw
  linarith only [he,mul_le_mul_of_nonneg_left hzw (show 0 ≤ b^2*y by positivity)]

theorem u0_touch {g v b : ℝ} (hg : g < 0) (hv : v < 0) (hb : 0 ≤ b) (w : ℝ) :
    u0 g b + (b^3/(3*g^2))*(v-g) - b^2/g*(w-b) ≤ u0 v (relu w) := by
  have he := contact_cubic (w:=w) hb (div_nonneg_of_nonpos hv.le hg.le)
  have hn : 0 < -3*v := by linarith
  apply le_of_mul_le_mul_left _ hn
  unfold u0
  apply sub_nonneg.mp
  convert he using 1
  field_simp [hg.ne,hv.ne]
  ring

theorem J_bound {a : ℝ} (ha : 1/2 ≤ a) : 0 ≤ J a ∧ J a ≤ 4 := by
  have hp : 0 < a := by linarith
  unfold J
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

theorem U_touch {u b w : ℝ} (hu : 1/2 ≤ u) (hb : 0 ≤ b) (hw : -1/1024 ≤ w)
    (a : ℝ) : base a b + (2*(a-1)/3+b)*(u-a) + (a-1+2*b)*(w-b) +
      ((u-a)^2/3 + (u-a)*(w-b) + (255/256)*(w-b)^2) ≤ U u w := by
  have hj := J_bound hu
  have ht : 0 ≤ u+w := by linarith
  rw [U_exact (by linarith) ht]
  unfold base phi
  rcases le_total 0 w with hp|hp
  · rw [min_eq_right hp]
    linarith only [sq_nonneg (w-b)]
  · rw [min_eq_left hp]
    have hg : -1/256 ≤ J u * w := by nlinarith [hj.1,hj.2]
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg w),
      mul_nonpos_of_nonpos_of_nonneg hp hb,sq_nonneg b]

#print axioms U_touch
#print axioms u0_touch

end
end MAIS.O4.Endpoint
