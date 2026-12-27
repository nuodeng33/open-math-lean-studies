import SecondOriginalConstantShift
import SecondOriginalXSection
import SecondOriginalHConstant

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 1000000
variable {R:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

/-- The exact first three low-row c-slopes of the original centered row
model. The manuscript's eta is 3*x*h, so the slope of row11 is -eta/3.
Rows10 and9 give 2s and 2r−V6*x*h. No residue, expansion, or assumption on
the size of c,x,u has been made. -/
theorem second_finite_actual_constant_slopes {Y:R[X]} (hy:Centered Y 32)
    (w:RowInput R):
    let z:RowInput R:={w with c:=0}
    let T:=sectionT Y w
    let V:=secV Y w
    let h:=hOf Y T
    (secRsub Y w).coeff 11=(secRsub Y z).coeff 11-w.c*(w.x*h) ∧
    (secRsub Y w).coeff 10=(secRsub Y z).coeff 10+2*w.c*w.s ∧
    (secRsub Y w).coeff 9=(secRsub Y z).coeff 9+
       w.c*(2*w.r-V.coeff 6*w.x*h):=by
  dsimp only
  let z:RowInput R:={w with c:=0}
  let T:=sectionT Y w
  let V:=secV Y w
  let h:=hOf Y T
  let P:=pOf Y (secD Y z)
  let C8:=secC Y w
  have ht:=sectionT_ok hy w
  have hG:=gauge_shift hy ht.cent ht.L7 w.t 0 w.s w.r
  dsimp only at hG
  have hP11 : P.coeff 11=w.x*h:=by
    change (pOf Y (dFactor T (wOf Y T) w.t 0 w.s w.r)).coeff 11=w.x*h
    rw [hG.2.2.2.2.1,ht.P11]
  have hP10 : P.coeff 10= -2*w.s:=by
    change (pOf Y (dFactor T (wOf Y T) w.t 0 w.s w.r)).coeff 10= -2*w.s
    rw [hG.2.2.2.2.2.1,ht.P10,zero_sub]
    ring
  have hP9 : P.coeff 9=V.coeff 6*w.x*h-2*w.r:=by
    change (pOf Y (dFactor T (wOf Y T) w.t 0 w.s w.r)).coeff 9=_
    rw [hG.2.2.2.2.2.2,ht.P9]
    rfl
  have hC:=secC_center hy w
  have hC11:C8.coeff 11=0:=coeff_eq_zero_of_natDegree_lt (by rw [hC.degree];decide)
  have hC10:C8.coeff 10=0:=coeff_eq_zero_of_natDegree_lt (by rw [hC.degree];decide)
  have hC9:C8.coeff 9=0:=coeff_eq_zero_of_natDegree_lt (by rw [hC.degree];decide)
  have hAff:=actual_original_low_c_affine hy w
  dsimp only at hAff
  have h11:=hAff 11 (Or.inl (by decide))
  have h10:=hAff 10 (Or.inl (by decide))
  have h9:=hAff 9 (Or.inl (by decide))
  change (secRsub Y w).coeff 11=(secRsub Y z).coeff 11-w.c*(P.coeff 11-P.coeff 8*C8.coeff 11) at h11
  change (secRsub Y w).coeff 10=(secRsub Y z).coeff 10-w.c*(P.coeff 10-P.coeff 8*C8.coeff 10) at h10
  change (secRsub Y w).coeff 9=(secRsub Y z).coeff 9-w.c*(P.coeff 9-P.coeff 8*C8.coeff 9) at h9
  rw [hP11,hC11,mul_zero,sub_zero] at h11
  rw [hP10,hC10,mul_zero,sub_zero] at h10
  rw [hP9,hC9,mul_zero,sub_zero] at h9
  exact ⟨h11,by linear_combination h10,by linear_combination h9⟩

#print axioms second_finite_actual_constant_slopes
end
end MultiplicationBudget.BRowBridge
