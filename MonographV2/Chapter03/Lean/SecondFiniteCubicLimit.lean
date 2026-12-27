import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 500000
variable {K Γ:Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private theorem finiteSmallMul (V:Valuation K Γ) {a b:K}
    (ha:V a≤1) (hb:V b<1):V (a*b)<1:=by
  rw [map_mul]
  calc
    V a*V b≤1*V b:=mul_le_mul_of_nonneg_right ha zero_le
    _<1:=by simpa only [one_mul] using hb

/-- Dividing the original high cubic by x³ and a chosen direction scale
gives the exact projective leading equation. All lower powers, including
the displacement term x*s, have strictly smaller valuation. No assumption
on the valuation of u/x³ is made. -/
theorem second_finite_pole_cubic (V:Valuation K Γ)
    (x u f c0 c1 c2 c3 s S:K) (hS:S≠0) (hx:1<V x)
    (h0:V (c0/S)≤1) (h1:V (c1/S)≤1) (h2:V (c2/S)≤1)
    (hs:V (s/S)≤1)
    (he:c0+c1*x+c2*x^2+c3*x^3+f*u-x*s=0):
    V (c3/S+(f/S)*(u/x^3))<1:=by
  have hx0:x≠0:=by rintro rfl;simp at hx
  have hi:V x⁻¹<1:=by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx
  have hi2:V (x⁻¹*x⁻¹)<1:=finiteSmallMul V hi.le hi
  have hi3:V (x⁻¹*x⁻¹*x⁻¹)<1:=finiteSmallMul V hi2.le hi
  have hdiff:V (c1/S-s/S)≤1:=V.map_sub_le h1 hs
  have hsum:V (c2/S*x⁻¹+(c1/S-s/S)*(x⁻¹*x⁻¹)+
      c0/S*(x⁻¹*x⁻¹*x⁻¹))<1:=
    V.map_add_lt (V.map_add_lt (finiteSmallMul V h2 hi) (finiteSmallMul V hdiff hi2))
      (finiteSmallMul V h0 hi3)
  have hh:c3*x^3+f*u= -(c2*x^2+(c1-s)*x+c0):=by linear_combination he
  have hrec:c3/S+(f/S)*(u/x^3)= -(c2/S*x⁻¹+(c1/S-s/S)*(x⁻¹*x⁻¹)+
      c0/S*(x⁻¹*x⁻¹*x⁻¹)):=by
    calc
      c3/S+(f/S)*(u/x^3)=(c3*x^3+f*u)/(S*x^3):=by field_simp [hx0,hS]
      _= _ := by rw [hh];field_simp [hx0,hS]
  rw [hrec,V.map_neg]
  exact hsum

/-- The projective infinity chart: if u/x³ itself is polar, the normalized
coefficient of u has zero residue. This handles the allowed inverse-v=0
boundary, rather than missing it by requiring finite v. -/
theorem second_finite_projective_infinity (V:Valuation K Γ) {v b a:K}
    (hv:1<V v) (ha:V a≤1) (h:V (a+b*v)<1):V b<1:=by
  have hv0:v≠0:=by rintro rfl;simp at hv
  have hi:V v⁻¹<1:=by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hv
  have hb:b=((a+b*v)-a)*v⁻¹:=by field_simp [hv0];ring
  rw [hb]
  exact finiteSmallMul V (V.map_sub_le h.le ha) hi

#print axioms second_finite_pole_cubic
#print axioms second_finite_projective_infinity
end
end MultiplicationBudget.BReflection.Semilinear
