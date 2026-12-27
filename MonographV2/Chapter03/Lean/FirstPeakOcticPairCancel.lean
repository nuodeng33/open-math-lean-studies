import SecondOriginalConstantShift

/-! Exact cancellation at the four paired rows over any nontrivial rational
algebra. No target label is truncated. At x = s = r = 0 and u = 2t, the
two octic divisors agree, and subtracting the eighth-slot multiple recovers
the full quotient remainder. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 42000
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] {Y : R[X]}
    {w : RowInput R} (hy : Centered Y 32) (x0 : w.x=0) (ut : w.u=2*w.t)
    (s0 : w.s=0) (r0 : w.r=0)

include hy x0 ut in
theorem divisor_agreement : vOf Y (secD Y w)=secC Y w := by
  rw [shifted_V hy,constantGap,lowCorr,x0,ut,sub_self,map_zero,zero_mul,zero_add,add_zero]

include hy x0 s0 r0 in
theorem short_remainder : (pOf Y (secD Y w)).natDegree≤8 := by
  have a := sectionT_ok hy w
  obtain ⟨_,_,_,_,j,k,l⟩ := gauge_shift hy a.cent a.L7 w.t w.c w.s w.r
  have jp : (pOf Y (sectionT Y w)).coeff 11=0 := by rw [a.P11,x0,zero_mul]
  have j11 : (pOf Y (secD Y w)).coeff 11=0 := j.trans jp
  have j10 : (pOf Y (secD Y w)).coeff 10=0 := by
    rw [show (pOf Y (secD Y w)).coeff 10=_ from k,a.P10,s0,mul_zero,sub_zero]
  have j9 : (pOf Y (secD Y w)).coeff 9=0 := by
    rw [show (pOf Y (secD Y w)).coeff 9=_ from l,a.P9,x0,r0]
    ring
  have e : (pOf Y (secD Y w)).natDegree≤11 := Nat.le_of_lt_succ (p_bound (secD_center hy w))
  have e10 := degree_drop_of_coeff e j11 (by decide : 0<11)
  have e9 := degree_drop_of_coeff e10 j10 (by decide : 0<10)
  exact degree_drop_of_coeff e9 j9 (by decide : 0<9)

include hy x0 ut s0 r0
theorem paired_identity :
    let P := pOf Y (secD Y w)
    P-C (P.coeff 8)*secC Y w=secS Y w := by
  let D := secD Y w
  let P := pOf Y D
  let B := secC Y w
  have b : Centered B 8 := secC_center hy w
  have p : P.natDegree≤8 := short_remainder hy x0 s0 r0
  have c : (C (P.coeff 8)*B).natDegree≤8 := (natDegree_C_mul_le ..).trans b.degree.le
  have e : (P-C (P.coeff 8)*B).coeff 8=0 := by
    rw [coeff_sub,coeff_C_mul,b.top,mul_one,sub_self]
  have r : (P-C (P.coeff 8)*B).natDegree≤7 :=
    degree_drop_of_coeff (bound_sub_same p c) e (by decide)
  have d : P+D*vOf Y D=secQuot Y w := modByMonic_add_div _ _
  have v : vOf Y D=B := divisor_agreement hy x0 ut
  rw [v] at d
  exact (div_modByMonic_unique (f:=secQuot Y w) (D+C (P.coeff 8)) (P-C (P.coeff 8)*B)
    b.monic ⟨by linear_combination d,degree_lt_of_bound r b.monic b.degree (by decide)⟩).2.symm

theorem paired_shift (j : ℕ) (hj : 4<j ∨ j=3) :
    (secRsub Y {w with c:=1}).coeff j-(secRsub Y {w with c:=0}).coeff j+
      (secS Y {w with c:=0}).coeff j=0 := by
  let z := {w with c:=0}
  have a : (secRsub Y {w with c:=1}).coeff j=(secRsub Y z).coeff j-
      1*((pOf Y (secD Y z)).coeff j-(pOf Y (secD Y z)).coeff 8*(secC Y z).coeff j) :=
    actual_original_low_c_affine hy _ j hj
  have e := paired_identity (w:=z) hy x0 ut s0 r0
  change pOf Y (secD Y z)-C ((pOf Y (secD Y z)).coeff 8)*secC Y z=secS Y z at e
  change _-(secRsub Y z).coeff j+(secS Y z).coeff j=_
  rw [a,←e,coeff_sub,coeff_C_mul]
  ring

#print axioms divisor_agreement
#print axioms short_remainder
#print axioms paired_identity
#print axioms paired_shift
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic
