import SecondFiniteCubicLimit

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 500000
variable {K Γ:Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- The distinct finite-x, polar-u original chart. All other coefficients
are bounded in the same direction scale, so the u coefficient must have
zero residue. This works for arbitrary ordered valuation groups. -/
theorem second_finite_u_pole_cubic (V:Valuation K Γ)
    (x u f c0 c1 c2 c3 s S:K) (hS:S≠0) (hx:V x≤1) (hu:1<V u)
    (h0:V (c0/S)≤1) (h1:V (c1/S)≤1) (h2:V (c2/S)≤1) (h3:V (c3/S)≤1)
    (hs:V (s/S)≤1)
    (he:c0+c1*x+c2*x^2+c3*x^3+f*u-x*s=0):V (f/S)<1:=by
  have hm (a b:K) (ha:V a≤1) (hb:V b≤1):V (a*b)≤1:=by
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul ha hb zero_le zero_le
  have hx2:V (x^2)≤1:=by rw [pow_two];exact hm x x hx hx
  have hx3:V (x^3)≤1:=by rw [pow_succ];exact hm (x^2) x hx2 hx
  have hr:V (c0/S+(c1/S)*x+(c2/S)*x^2+(c3/S)*x^3-x*(s/S))≤1:=
    V.map_sub_le (V.map_add_le (V.map_add_le (V.map_add_le h0 (hm _ _ h1 hx)) (hm _ _ h2 hx2)) (hm _ _ h3 hx3)) (hm _ _ hx hs)
  have heq:(f/S)*u=-(c0/S+(c1/S)*x+(c2/S)*x^2+(c3/S)*x^3-x*(s/S)):=by
    field_simp [hS]
    linear_combination he
  have hf:V ((f/S)*u)≤1:=by rw [heq,V.map_neg];exact hr
  have hu0:u≠0:=by rintro rfl;simp at hu
  have hi:V u⁻¹<1:=by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hu
  have hcancel:(f/S)=((f/S)*u)*u⁻¹:=by field_simp [hu0]
  rw [hcancel,map_mul]
  calc
    V ((f/S)*u)*V u⁻¹≤1*V u⁻¹:=mul_le_mul_of_nonneg_right hf zero_le
    _<1:=by simpa only [one_mul] using hi

#print axioms second_finite_u_pole_cubic
end
end MultiplicationBudget.BReflection.Semilinear
