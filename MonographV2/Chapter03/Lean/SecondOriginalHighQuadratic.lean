import SecondOriginalOctic

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

theorem high_remainder_numerator {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let D := secD Y w
    let U := wbar (secV Y w) (secW Y w)
    let P := twelfthGap Y w
    let A := pOf Y D + C w.x*(P*U) + C (w.u-2*w.t)*P
    secS Y w=A%ₘsecC Y w := by
  let D := secD Y w
  let U := wbar (secV Y w) (secW Y w)
  let W := secW Y w
  let C8 := secC Y w
  let P := twelfthGap Y w
  let A := pOf Y D + C w.x*(P*U) + C (w.u-2*w.t)*P
  let B := C w.x * U + C (w.u-2*w.t)
  let H := D+(W+C w.x)*B
  have hd : P = D-C8*(W+C w.x) := rfl
  have hq : pOf Y D+D*vOf Y D=secQuot Y w := modByMonic_add_div _ _
  have hv : vOf Y D = C8 + B := shifted_V hy w
  have he : secQuot Y w=A+C8*H := by
    rw [←hq,hv]
    unfold A H
    rw [hd]
    unfold B
    ring
  have hc : C8.Monic := (secC_center hy w).monic
  have hz : (C8*H)%ₘC8=0 := (modByMonic_eq_zero_iff_dvd hc).mpr (dvd_mul_right _ _)
  change secQuot Y w%ₘC8=A%ₘC8
  rw [he,add_modByMonic,hz,add_zero]

theorem high_eq_seven {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y w
    let V := secV Y w
    let W := secW Y w
    (secS Y w).coeff 7 = (pOf Y T).coeff 7 +
      w.x*((lOf Y T).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-V.coeff 4*w.x*hOf Y T := by
  let T := sectionT Y w
  let D := secD Y w
  let V := secV Y w
  let W := secW Y w
  let U := wbar V W
  let C8 := secC Y w
  let P := twelfthGap Y w
  let A := pOf Y D + C w.x*(P*U) + C (w.u-2*w.t)*P
  have hc : Centered C8 8 := secC_center hy w
  have hd : Centered D 12 := secD_center hy w
  have ht : SectionOK Y w T := sectionT_ok hy w
  have hu : Centered U 4 := wbar_top V W
  have hp : P.natDegree ≤ 6 ∧ P.coeff 6=w.f ∧ P.coeff 5=w.g ∧
        P.coeff 3=(lOf Y T).coeff 3-w.x*hOf Y T := gap_shape hy w
  have hpu : (P*U).natDegree ≤ 10 := natDegree_mul_le.trans (by rw [hu.degree];have := hp.1;omega)
  have hA : A.natDegree ≤ 11 := bound_add_same
    (bound_add_same (Nat.le_of_lt_succ (p_bound hd)) ((natDegree_C_mul_le ..).trans
       (hpu.trans (by decide)))) ((natDegree_C_mul_le ..).trans (hp.1.trans (by decide)))
  have h7 : (secS Y w).coeff 7=A.coeff 7-C8.coeff 6*A.coeff 9-C8.coeff 5*A.coeff 10-
      (C8.coeff 4-C8.coeff 6^2)*A.coeff 11 := by
    rw [high_remainder_numerator hy w]
    exact octic_slot7 hA hc
  have hc6 : C8.coeff 6=V.coeff 6 := cFactor_high _ _ (by decide)
  have hc5 : C8.coeff 5=V.coeff 5 := cFactor_high _ _ (by decide)
  have hc4 : C8.coeff 4=V.coeff 4-w.x := by
    change (V-(C w.x*U+C w.u)).coeff 4=_
    rw [coeff_sub,coeff_add,coeff_C_mul,hu.top,coeff_C,ite_eq_right (by decide),add_zero,mul_one]
  have hu2 : U.coeff 2=V.coeff 6-W.coeff 2 := by
    simp only [U,wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  have hu1 : U.coeff 1=V.coeff 5-W.coeff 1 := by
    simp only [U,wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  have hg := gauge_shift hy ht.cent ht.L7 w.t w.c w.s w.r
  have p11 : (pOf Y D).coeff 11=w.x*hOf Y T := hg.2.2.2.2.1.trans ht.P11
  have p10 : (pOf Y D).coeff 10=0-2*w.s :=
    hg.2.2.2.2.2.1.trans (congrArg (fun x => x-2*w.s) ht.P10)
  have p9 : (pOf Y D).coeff 9=V.coeff 6*w.x*hOf Y T-2*w.r :=
    hg.2.2.2.2.2.2.trans (congrArg (fun x => x-2*w.r) ht.P9)
  have p7 : (pOf Y D).coeff 7=(pOf Y T).coeff 7-2*w.s*V.coeff 5-2*w.r*V.coeff 6 := shifted_P7 hy w
  have hj := gap_quartic_slots hp.1 hu
  have h11 := coeff_eq_zero_above hpu (by decide : 10 < 11)
  have h11' := coeff_eq_zero_above hp.1 (by decide : 6 < 11)
  have h10' := coeff_eq_zero_above hp.1 (by decide : 6 < 10)
  have h9' := coeff_eq_zero_above hp.1 (by decide : 6 < 9)
  have h7' := coeff_eq_zero_above hp.1 (by decide : 6 < 7)
  change (secS Y w).coeff 7 = (pOf Y T).coeff 7 +
      w.x*((lOf Y T).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-V.coeff 4*w.x*hOf Y T
  rw [h7]
  simp only [A,coeff_add,coeff_C_mul,p11,p10,p9,p7,hc6,hc5,hc4,h11,h11',h10',h9',h7',
    hj.1,hj.2.1,hj.2.2,hu1,hu2,hp.2.1,hp.2.2.1,hp.2.2.2]
  ring

/-- The physical E0 equation and the corrected mixed coefficient. -/
theorem actual_second_high_quadratic {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y w
    let Z := sectionT Y {w with x:=0}
    let W := wOf Y Z
    let h0 := (pOf Y Z).coeff 7
    let h1 := (lOf Y Z).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f
    let H := 120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+Y.coeff 27
    6*(secS Y w).coeff 7=6*h0+6*w.x*h1-H*w.x^2 ∧
    8*((lOf Y T).coeff 3-w.x*hOf Y T)-Y.coeff 29*w.f-Y.coeff 30*w.g=
      8*h1+3*((8*w.a-3*Y.coeff 30)*w.g+(8*w.b-3*Y.coeff 29)*w.f)-4*w.x*H := by
  dsimp only
  have h := zero_section_shifts hy w
  have t := actual_second_H_constant hy {w with x:=0}
  dsimp only at h t
  have hc := t.2.2.2.2
  have hw2 := t.2.2.1
  have hw1 := t.2.2.2.1
  have hq := two_half (w.x*hOf Y (sectionT Y {w with x:=0}))
  constructor
  · rw [high_eq_seven hy w]
    simp only [secV,secW,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,←hc]
    linear_combination -3*w.x*hq
  · rw [h.2.2.2.1,h.1,hw2,hw1,←hc]
    linear_combination -4*hq

#print axioms high_remainder_numerator
#print axioms high_eq_seven
#print axioms actual_second_high_quadratic
end
end MultiplicationBudget.BRowBridge
