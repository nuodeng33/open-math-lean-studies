import AffinePrefixDiscriminant
namespace StructureCompetition.PrefixFamilies
noncomputable section
def refH (b y : ℝ) : ℝ :=
  62100*b^4-2700*b^3*y+3060*b^2*y^2-80*b*y^3+9*y^4
theorem refH_lower (b y : ℝ) : (b^2+y^2)^2 ≤ refH b y := by
  have h1 : b^2+y^2 ≤ 9*y^2-80*b*y+260*b^2 := by
    nlinarith [sq_nonneg (5*b-y), sq_nonneg b]
  have h2 : b^2+y^2 ≤ 2800*y^2-2700*b*y+62100*b^2 := by
    nlinarith [sq_nonneg (b-y/2),sq_nonneg b,sq_nonneg y]
  have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
  have k2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg b)
  unfold refH
  nlinarith only [k1,k2]
theorem perturbed_quartic_positive (a b c d e x y : ℝ)
    (ha : |a| ≤ 1/10) (hb : |b| ≤ 1/10) (hc : |c| ≤ 1/10)
    (hd : |d| ≤ 1/10) (he : |e| ≤ 1/10) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < refH x y + a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4 := by
  let t := (x^2+y^2)^2
  have ht : 0<t := by
    unfold t
    rcases h with hx|hy
    · exact pow_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)) 2
    · exact pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)) 2
  have hxy : |x*y| ≤ x^2+y^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have hxx : |x^2| ≤ x^2+y^2 := by rw [abs_of_nonneg (sq_nonneg x)]; exact le_add_of_nonneg_right (sq_nonneg y)
  have hyy : |y^2| ≤ x^2+y^2 := by rw [abs_of_nonneg (sq_nonneg y)]; exact le_add_of_nonneg_left (sq_nonneg x)
  have absProd (u v : ℝ) (hu : |u| ≤ x^2+y^2) (hv : |v| ≤ x^2+y^2) :
      |u*v| ≤ t := by
    rw [abs_mul]
    change |u| * |v| ≤ (x^2+y^2)^2
    rw [pow_two]
    exact mul_le_mul hu hv (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h4 : |x^4| ≤ t := by rw [show x^4=x^2*x^2 by ring];exact absProd _ _ hxx hxx
  have h31 : |x^3*y| ≤ t := by rw [show x^3*y=x^2*(x*y) by ring];exact absProd _ _ hxx hxy
  have h22 : |x^2*y^2| ≤ t := absProd _ _ hxx hyy
  have h13 : |x*y^3| ≤ t := by rw [show x*y^3=(x*y)*y^2 by ring];exact absProd _ _ hxy hyy
  have h04 : |y^4| ≤ t := by rw [show y^4=y^2*y^2 by ring];exact absProd _ _ hyy hyy
  have err (z v : ℝ) (hz : |z| ≤ 1/10) (hv : |v| ≤ t) : -(1/10)*t ≤ z*v := by
    have hh : |z*v| ≤ (1/10)*t := by
      rw [abs_mul]
      exact mul_le_mul hz hv (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hh).1]
  have e1 := err a _ ha h4
  have e2 := err b _ hb h31
  have e3 := err c _ hc h22
  have e4 := err d _ hd h13
  have e5 := err e _ he h04
  have lo : t ≤ refH x y := refH_lower x y
  linarith
#print axioms perturbed_quartic_positive
end
end StructureCompetition.PrefixFamilies
