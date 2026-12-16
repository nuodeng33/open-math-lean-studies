import MAISO4Budget
/-! # The geometric stability payment for one projected row -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}


theorem angular_bridge (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |w*(1-w)-z*(1-z)| ≤ |w-z| := by
  rw [show w*(1-w)-z*(1-z) = (w-z)*(1-w-z) by ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem transfer (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hd : r*(1-r)*(w-z)^2 ≤ r-t) :
    basic r w ≤ allowed t ((1-t)*z) ((1-t)*(1-z)) + (1000000/12)*(r-t) := by
  have hr0 := ht.trans htr
  have hp := sub_nonneg.mpr hr
  have hwz := angular_bridge hw hw' hz hz'
  have hk : (r*(1-r)^2 * (w*(1-w)-z*(1-z)))^2 ≤ r*(1-r)^3*(r-t) := by
    have hk' : (w*(1-w)-z*(1-z))^2 ≤ (w-z)^2 := sq_le_sq.mpr hwz
    calc
      _ ≤ (r*(1-r)^2)^2*(w-z)^2 := by rw [mul_pow]; gcongr
      _ = r*(1-r)^3*(r*(1-r)*(w-z)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have ha := angular_penalty hr0 hr (sub_nonneg.mpr htr) hk
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 4180 by norm_num),← abs_mul,← abs_mul] at ha
  have ha' := (le_abs_self _).trans ha
  have h1 := fourth_term ht htr hr
  have h2 : |1-3*r| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : |z*(1-z)| ≤ 1/4 := by
    rw [abs_of_nonneg (mul_nonneg hz (sub_nonneg.mpr hz'))]
    nlinarith only [sq_nonneg (2*z-1)]
  have h4 : 4180*(1-3*r)*(r*(1-r)^2 - t*(1-t)^2)*(z*(1-z)) ≤
      4180*2*(r-t)*(1/4) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4180)]
    have hD := sub_nonneg.mpr htr
    gcongr
  have h5 : 0 ≤ t*(1-t)^2*(r-t)*z*(1-z) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht (sq_nonneg _)) (sub_nonneg.mpr htr))
      hz) (sub_nonneg.mpr hz')
  unfold basic allowed
  linarith only [ha',h4,h5,htr]

#print axioms transfer

end
end MAIS.O4.Dense
