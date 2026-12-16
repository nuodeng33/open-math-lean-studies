import MAISO4Corners
/-! # One homogeneous degree-twenty sign test
The ratio bound concerns the actual pair of moments; no assumption of a
maximizer of the intercept or scale, or of a positive second moment. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

open MeasureTheory SparseUniform O4FirstCap Rank

def gain (a b c : ℝ) :=
  let L := b^2+c^2
  let D := a^2+L
  1/4+a^2/(12*D)+basic (L/D) (b^2/L)/1000000

def G (a b c : ℝ) :=
  let L := b^2+c^2
  let D := a^2+L
  750264*D^4*L + 250000*a^2*D^3*L + 12540*a^4*(a^2-2*L)*b^2*c^2

def F (a b c T : ℝ) :=
  let L := b^2+c^2
  let D := a^2+L
  a^3*b*c*H a b c (-T)*G a b c - 12500*D^4*L*(M a b c (-T))^2

def Central : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    ∀ T : ℝ, 0 ≤ T → T ≤ a+b+c → 0 ≤ F a b c T

set_option maxHeartbeats 1600000 in
theorem gain_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    gain a b c = G a b c / (3000000*(a^2+(b^2+c^2))^4*(b^2+c^2)) := by
  unfold gain basic G
  dsimp
  field_simp
  ring

theorem compare (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : ℝ) (h : 0 ≤ F a b c (-d)) :
    (M a b c d / (120*a^2*b*c))^2 ≤ gain a b c * (H a b c d / (60*a*b*c)) := by
  rw [gain_eq ha hb hc]
  unfold F at h
  simp only [neg_neg] at h
  field_simp
  linarith only [h]

theorem basic_nonneg (hr : 0 ≤ r) (hu : r ≤ 1) (hw : 0 ≤ w) (hv : w ≤ 1) :
    0 ≤ basic r w := by
  have h1 : (3*r-1)*(1-r) ≤ 1/3 := by nlinarith only [sq_nonneg (3*r-2)]
  have h2 : r*(1-r) ≤ 1/4 := by nlinarith only [sq_nonneg (2*r-1)]
  have h3 : w*(1-w) ≤ 1/4 := by nlinarith only [sq_nonneg (2*w-1)]
  have h4 := mul_le_mul h1 h2 (mul_nonneg hr (sub_nonneg.mpr hu)) (by norm_num)
  have h5 := mul_le_mul h4 h3 (mul_nonneg hw (sub_nonneg.mpr hv)) (by norm_num)
  unfold basic
  linarith only [h5]

set_option maxHeartbeats 1200000 in
theorem affine_gain (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {d : ℝ} (hd : 0 ≤ d) :
    (M a b c d / (120*a^2*b*c))^2 ≤ gain a b c * (H a b c d / (60*a*b*c)) := by
  let V := a^2 + (b^2+c^2)
  let u := (a+b+c)/2+d
  have hh : H a b c d / (60*a*b*c) = u^2 + V/12 := by
    unfold H delta relu u V
    repeat' rw [max_eq_right (by positivity)]
    field_simp
    ring
  have hm : M a b c d / (120*a^2*b*c) = u/2 + a/12 := by
    unfold M H delta relu u
    repeat' rw [max_eq_right (by positivity)]
    field_simp
    ring
  have hV : 0 < V := by unfold V; positivity
  have hi : 0 ≤ basic ((b^2+c^2)/V) (b^2/(b^2+c^2)) := by
    apply basic_nonneg (by positivity) ((div_le_one hV).mpr (by unfold V; nlinarith))
      (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith))
  rw [hh,hm]
  calc
    _ ≤ (1/4+a^2/(12*V)) * (u^2 + V/12) := by
      field_simp
      nlinarith only [sq_nonneg (V-2*a*u)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg hi (by norm_num))) (by positivity)

theorem compare_all (h : Central) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : ℝ) :
    (M a b c d / (120*a^2*b*c))^2 ≤ gain a b c * (H a b c d / (60*a*b*c)) := by
  rcases le_total 0 d with hd|hd
  · exact affine_gain ha hb hc hd
  rcases le_total (-d) (a+b+c) with hh|hh
  · exact compare ha hb hc d (h a b c ha hb hc _ (neg_nonneg.mpr hd) hh)
  unfold M H delta relu
  repeat' rw [max_eq_left (by linarith)]
  simp

#print axioms compare_all

end
end MAIS.O4.Dense
