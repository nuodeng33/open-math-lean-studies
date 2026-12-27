import SecondOriginalConstantShift

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 1200000
variable {R:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

/-- Exact original four paired cancellations at the constant-pole base
x=0,u=2t,s=r=c=0. Algebraically C8=vOf(Y,D) and P has degree≤8,
so S is P with the degree-eight pivot removed. This is the unexpanded
physical identity from which the original divided-difference chart starts. -/
theorem second_finite_constant_pair_base {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (hx:w.x=0) (hu:w.u=2*w.t) (hs:w.s=0) (hr:w.r=0):
    secS Y w=pOf Y (secD Y w)-C ((pOf Y (secD Y w)).coeff 8)*secC Y w:=by
  let D:=secD Y w
  let C8:=secC Y w
  let P:=pOf Y D
  let T:=sectionT Y w
  have ht:=sectionT_ok hy w
  have hd:=secD_center hy w
  have hC:=secC_center hy w
  have H:=gauge_shift hy ht.cent ht.L7 w.t w.c w.s w.r
  dsimp only at H
  have hVC:vOf Y D=C8:=by
    change vOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)=C8
    rw [H.1]
    unfold C8 secC cFactor lowCorr secV secW
    rw [hx,hu,map_zero,zero_mul,zero_add]
  have hP11:P.coeff 11=0:=by
    change (pOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 11=0
    rw [H.2.2.2.2.1,ht.P11,hx,zero_mul]
  have hP10:P.coeff 10=0:=by
    change (pOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 10=0
    rw [H.2.2.2.2.2.1,ht.P10,hs,mul_zero,sub_zero]
  have hP9:P.coeff 9=0:=by
    change (pOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 9=0
    rw [H.2.2.2.2.2.2,ht.P9,hx,hr,mul_zero,zero_mul,mul_zero,sub_zero]
  have hp11:P.natDegree≤11:=Nat.le_of_lt_succ (p_bound (Y:=Y) hd)
  have hp10:P.natDegree≤10:=degree_drop_of_coeff hp11 hP11 (by decide)
  have hp9:P.natDegree≤9:=degree_drop_of_coeff hp10 hP10 (by decide)
  have hp8:P.natDegree≤8:=degree_drop_of_coeff hp9 hP9 (by decide)
  let R0:=P-C (P.coeff 8)*C8
  have hR8:R0.natDegree≤8:=by
    unfold R0
    exact bound_sub_same hp8 ((natDegree_C_mul_le ..).trans hC.degree.le)
  have hRtop:R0.coeff 8=0:=by
    unfold R0
    rw [coeff_sub,coeff_C_mul,hC.top,mul_one,sub_self]
  have hR7:R0.natDegree≤7:=degree_drop_of_coeff hR8 hRtop (by decide)
  have hQ:=modByMonic_add_div (Y/ₘD) D
  change P+D*vOf Y D=Y/ₘD at hQ
  rw [hVC] at hQ
  have hdecomp:R0+C8*(D+C (P.coeff 8))=Y/ₘD:=by
    unfold R0
    linear_combination hQ
  exact (div_modByMonic_unique (D+C (P.coeff 8)) R0 hC.monic
    ⟨hdecomp,degree_lt_of_bound hR7 hC.monic hC.degree (by decide)⟩).2

/-- In the exact paired base, the slope of each ORIGINAL low row
j=7,6,5,3 is minus the corresponding high row. This is a genuine equality
for arbitrary c, not just a derivative evaluated at a chosen sample. -/
theorem second_finite_constant_pair_affine {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (hx:w.x=0) (hu:w.u=2*w.t) (hs:w.s=0) (hr:w.r=0) (hc:w.c=0)
    (c:R) (j:ℕ) (hj:4<j∨j=3):
    (secRsub Y {w with c:=c}).coeff j=(secRsub Y w).coeff j-c*(secS Y w).coeff j:=by
  let z:RowInput R:={w with c:=c}
  have hzz:({z with c:=0}:RowInput R)=w:=by
    cases w
    simp_all [z]
  have H:=actual_original_low_c_affine hy z j hj
  rw [hzz] at H
  have hS:=second_finite_constant_pair_base hy w hx hu hs hr
  rw [hS,coeff_sub,coeff_C_mul]
  exact H

#print axioms second_finite_constant_pair_affine
end
end MultiplicationBudget.BRowBridge
