import Mathlib.Tactic

namespace MF25.ComplexAngleBoxes

/-- For the Gaussian l¹ norm used in all boxes, multiplication is
submultiplicative. This makes the same integer row sums operator bounds. -/
theorem gaussian_product (a b c d : ℝ) :
    |a*c-b*d|+|a*d+b*c| ≤ (|a|+|b|)*(|c|+|d|) := by
  calc
    |a*c-b*d|+|a*d+b*c| ≤ (|a*c|+|b*d|)+(|a*d|+|b*c|) :=
      add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ = _ := by simp only [abs_mul]; ring

/-- The scaled integer step and Lipschitz inequalities used by the verifier
imply strict self-mapping of the complex ball. -/
theorem integer_certificate {A H R n d : ℝ} (hA : 0<A) (hH : 0<H) (hR : 0<R)
    (h : d*H*R^2+n < A*H*R) :
    d/A+(n/(A*H*R))*(1/R) < 1/R := by
  field_simp [ne_of_gt hA,ne_of_gt hH,ne_of_gt hR]
  nlinarith

theorem geometric_count : 2*278+29=585 ∧ 1611+425+585*11=8471 := by decide

#print axioms gaussian_product
#print axioms integer_certificate
#print axioms geometric_count
end MF25.ComplexAngleBoxes
