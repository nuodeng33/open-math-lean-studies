module

public import PairBBound.Mixed

/-! PAIR-CHARTS. Explicit triangular inversion and bounded displacement formulas in the small-denominator chart. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

namespace Mixed
variable (P : Mixed)
variable {R X Z x y z t ℓ δ : ℝ}


def toX (x ℓ : ℝ) := (ℓ*x-P.a)/P.w
def toZ (x y z ℓ : ℝ) := (ℓ*y-P.b-P.h*P.toX x ℓ-P.j*z)/P.w

lemma first_toX (hw : P.w ≠ 0) (x ℓ : ℝ) : P.first (P.toX x ℓ) = ℓ*x := by
  rw [first,toX,mul_div_cancel₀ _ hw,add_sub_cancel]

lemma second_toZ (hw : P.w ≠ 0) (x y z ℓ : ℝ) :
    P.second (P.toX x ℓ) (P.toZ x y z ℓ) z = ℓ*y := by
  rw [second,toZ,mul_div_cancel₀ _ hw];ring

lemma offsetX (hw : P.w ≠ 0) (X x ℓ : ℝ) :
    P.toX x ℓ-X = -(P.first X-ℓ*x)/P.w := by
  rw [toX,first];field_simp;ring

lemma offsetZ (hw : P.w ≠ 0) (X Z x y z ℓ : ℝ) :
    P.toZ x y z ℓ-Z =
      (-(P.second X Z z-ℓ*y)-P.h*(P.toX x ℓ-X))/P.w := by
  rw [toZ,second];field_simp;ring

lemma offsetThird (X Z X' Z' z : ℝ) :
    P.third X' Z' z-P.third X Z z =
      (P.k+2*P.w*Z)*(X'-X)+(P.m+2*P.w*X')*(Z'-Z) := by
  unfold third;ring

lemma quadratic_eq (hr : R ≠ 0) (hw : P.w ≠ 0) (x y : ℝ) :
    P.quadratic R x y = 2*x*P.v R x y := by
  unfold quadratic u;field_simp

lemma uvw (hr : 0 < R) (hw : 1/2 ≤ |P.w|) (hh : |P.h| ≤ 1) (hj : |P.j| ≤ 1)
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |P.u R x| ≤ 2 ∧ |P.v R x y| ≤ 6 ∧ |P.q| ≤ 2 ∧ |P.quadratic R x y| ≤ 12*R := by
  have hn : 0 < |P.w| := by linarith
  have hu : |P.u R x| ≤ 2 := by
    rw [u,abs_div,abs_mul,abs_of_pos hr,div_le_iff₀ (mul_pos hr hn)]
    nlinarith only [hx,mul_le_mul_of_nonneg_left hw hr.le]
  have hv : |P.v R x y| ≤ 6 := by
    rw [v,abs_div,div_le_iff₀ hn]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_div,abs_of_pos hr]
    have hm := mul_le_mul hh hu (abs_nonneg _) zero_le_one
    have hk : |y|/R ≤ 1 := by rwa [div_le_iff₀ hr,one_mul]
    linarith only [hm,hk,hw]
  refine ⟨hu,hv,?_,?_⟩
  · rw [q,abs_div,abs_neg,div_le_iff₀ hn];linarith only [hj,hw]
  rw [P.quadratic_eq hr.ne' (abs_pos.mp hn),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_le_mul hx hv (abs_nonneg _) hr.le]

end Mixed

end
end MultiplicationBudget.PairBBound
