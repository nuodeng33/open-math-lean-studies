import SecondOriginalValuation

namespace MultiplicationBudget.BRowBridge
noncomputable section
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
set_option maxHeartbeats 700000

private theorem coeff_bound (V : Valuation K Γ) (a x : K) (ha : V a ≤ 1) :
    V (a*x) ≤ V x := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right ha zero_le).trans (one_mul _).le

/-- A unit leading cubic coefficient dominates the three integral
coefficients at a pole. No choice of a uniformizer is necessary. -/
theorem shift_cubic_pole (V : Valuation K Γ) (x a b c d : K)
    (hx : 1 < V x) (ha : V a ≤ 1) (hb : V b ≤ 1) (hc : V c ≤ 1) (hd : V d=1) :
    V (a+b*x+c*x^2+d*x^3) = (V x)^3 := by
  have h0 : 0 < V x := zero_lt_one.trans hx
  have h2 : V x < (V x)^2 := by
    simpa only [pow_two,mul_one] using mul_lt_mul_of_pos_left hx h0
  have h3 : (V x)^2 < (V x)^3 := by
    simpa only [mul_one,pow_succ] using mul_lt_mul_of_pos_left hx (pow_pos h0 2)
  have hsmall : V (a+b*x+c*x^2) < (V x)^3 :=
    V.map_add_lt (V.map_add_lt (ha.trans_lt (hx.trans (h2.trans h3)))
      ((coeff_bound V b x hb).trans_lt (h2.trans h3)))
      ((coeff_bound V c (x^2) hc).trans_lt (by rw [map_pow];exact h3))
  have hbig : V (d*x^3)=(V x)^3 := by rw [map_mul,hd,one_mul,map_pow]
  exact (V.map_add_eq_of_lt_right (hsmall.trans_eq hbig.symm)).trans hbig

/-- Exact exceptional-range comparison from the three rows, keeping
the coefficient of u in the mixed row and the sign of 5b. -/
theorem shift_pole_or_finite (V : Valuation K Γ) (A B C f g x s J a b r u : K)
    (hf : 0 < V f) (hb : V (b+1) < 1) (hJ : V (J-5*f)=V f)
    (h5 : V (5:K) ≤ 1) (hg : V g < 1) (hr : V r ≤ 1)
    (hA : V A ≤ V f * (max 1 (V x))^3)
    (hC : V C ≤ V f * (max 1 (V x))^3)
    (har : V (a*r) ≤ V f)
    (hB : 1 < V x → V B = (V x)^3)
    (e1 : A+f*u-x*s=0) (e2 : B+g*u-x*r=0) (e3 : C+J*u+5*x*(a*r+b*s)=0) :
    V x ≤ 1 ∧ V u ≤ 1 ∧ V (x*s) ≤ V f := by
  have hx : V x ≤ 1 := by
    by_contra! hx
    rw [max_eq_right hx.le] at hA hC
    have hb1 : V b ≤ 1 := by
      have h := V.map_sub_le hb.le (map_one V).le
      rwa [add_sub_cancel_right] at h
    have hx0 : 0 < V x := zero_lt_one.trans hx
    have h2 : V x < (V x)^2 := by
      simpa only [pow_two,mul_one] using mul_lt_mul_of_pos_left hx hx0
    have h3 : (V x)^2 < (V x)^3 := by
      simpa only [mul_one,pow_succ] using mul_lt_mul_of_pos_left hx (pow_pos hx0 2)
    have hxar : V (x*(a*r)) ≤ V f * (V x)^3 := by
      rw [mul_comm x,map_mul]
      exact mul_le_mul har (h2.trans h3).le zero_le zero_le
    have h : (J+5*b*f)*u = -(C+5*(b*A)+5*(x*(a*r))) := by
      linear_combination e3 + 5*b*e1
    have hL : V ((J+5*b*f)*u) ≤ V f * (V x)^3 := by
      rw [h,V.map_neg]
      exact V.map_add_le (V.map_add_le hC
        ((coeff_bound V _ _ h5).trans ((coeff_bound V _ _ hb1).trans hA)))
        ((coeff_bound V _ _ h5).trans hxar)
    rw [map_mul,corrected_shift_slope V f b J hf hb hJ h5] at hL
    have hu : V u ≤ (V x)^3 := by
      by_contra! hbad
      exact (not_lt_of_ge hL) (mul_lt_mul_of_pos_left hbad hf)
    have hgu : V (g*u) < (V x)^3 := by
      rw [map_mul]
      calc
        _ ≤ V g * (V x)^3 := mul_le_mul_of_nonneg_left hu zero_le
        _ < 1 * (V x)^3 := mul_lt_mul_of_pos_right hg (pow_pos hx0 3)
        _ = _ := one_mul _
    have hxr : V (x*r) < (V x)^3 := by
      rw [mul_comm x]
      exact (coeff_bound V r x hr).trans_lt (h2.trans h3)
    have hlt := V.map_sub_lt hxr hgu
    rw [show x*r-g*u=B by linear_combination -e2,hB hx] at hlt
    exact (lt_irrefl _ hlt)
  rw [max_eq_left hx,one_pow,mul_one] at hA hC
  exact ⟨hx,corrected_shift_bounds V A C f x s J a b r u hf hb hJ h5 hx hA hC har e1 e3⟩

#print axioms shift_cubic_pole
#print axioms shift_pole_or_finite
end
end MultiplicationBudget.BRowBridge
