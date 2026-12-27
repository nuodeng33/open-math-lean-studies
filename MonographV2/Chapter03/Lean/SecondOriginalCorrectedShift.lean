import SecondOriginalUSlope
import SecondOriginalShiftRows

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000

theorem small_displacement {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (j : ℕ) (hj : 1 < j) :
    let z := {w with c:=0,s:=0,r:=0}
    (secS Y w).coeff j=(secS Y z).coeff j-(small w.c w.s w.r * constantGap Y w).coeff j := by
  let z := {w with c:=0,s:=0,r:=0}
  let E := small w.c w.s w.r
  let D := secD Y z
  let C8 := secC Y z
  let U := constantGap Y z
  let V := vOf Y D
  let Q := secQuot Y z
  let Q' := secQuot Y w
  let J := Q'-Q+E*V
  have hC : Centered C8 8 := secC_center hy z
  have hd : Centered D 12 := secD_center hy z
  have he : E.natDegree ≤ 2 := small_bound _ _ _
  have hD : D+E = secD Y w := by
    let T := sectionT Y w
    let W := secW Y w
    change dFactor T W w.t 0 0 0+small w.c w.s w.r=dFactor T W w.t w.c w.s w.r
    unfold dFactor small
    rw [map_zero]
    ring
  have hJ : J.natDegree ≤ 1 := by
    have h := twelfth_displacement_bound (b:=1) hy hd he (by decide) (by decide) (by decide)
    rw [hD] at h
    exact h
  have hv : V=C8+U := shifted_V hy z
  have hU : U.natDegree ≤ 4 := lowCorr_bound _ _ _ _
  have hu : (E*U).natDegree ≤ 6 := natDegree_mul_le.trans (by omega)
  have hb : (J-E*U).natDegree ≤ 6 := bound_sub_same (hJ.trans (by decide)) hu
  have hzero : (C8*E)%ₘ C8=0 := (modByMonic_eq_zero_iff_dvd hC.monic).mpr (dvd_mul_right _ _)
  have hr : (J-E*U)%ₘ C8=J-E*U :=
    (modByMonic_eq_self_iff hC.monic).mpr (degree_lt_of_bound hb hC.monic hC.degree (by decide))
  have hq : Q'=Q+(J-E*U)-C8*E := by
    unfold J
    rw [hv]
    ring
  have hS : secS Y w = secS Y z+(J-E*U) := by
    change Q'%ₘ C8 = Q%ₘ C8 + (J-E*U)
    rw [hq,sub_modByMonic,add_modByMonic,hzero,hr,sub_zero]
  change (secS Y w).coeff j=(secS Y z).coeff j-(E*U).coeff j
  rw [hS,coeff_add,coeff_sub,coeff_eq_zero_above hJ hj]
  ring

omit [Nontrivial R] in
theorem crossed_displacements (Y : R[X]) (w : RowInput R) :
    let U := wbar (secV Y w) (secW Y w)
    let P := small w.c w.s w.r * constantGap Y w
    P.coeff 6=w.x*w.s ∧ P.coeff 5=w.x*w.r ∧
      P.coeff 3=w.x*(w.s*U.coeff 1+w.r*U.coeff 2) := by
  let G := constantGap Y w
  let U := wbar (secV Y w) (secW Y w)
  have eg : G=C w.x*U+C (w.u-2*w.t) := rfl
  have hGapDegree : G.natDegree ≤ 4 := lowCorr_bound _ _ _ _
  have h6 := coeff_eq_zero_above hGapDegree (by decide : 4 < 6)
  have h5 := coeff_eq_zero_above hGapDegree (by decide : 4 < 5)
  have h4 : G.coeff 4=w.x := by
    rw [eg,coeff_add,coeff_C_mul,show U.coeff 4=1 by simp only [U,wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X];norm_num,
      coeff_C,ite_eq_right (by decide),mul_one,add_zero]
  have h3 : G.coeff 3=0 := lowCorr_prev _ _ _ _
  have h2 : G.coeff 2=w.x*U.coeff 2 := by
    rw [eg,coeff_add,coeff_C_mul,coeff_C,ite_eq_right (by decide),add_zero]
  have h1 : G.coeff 1=w.x*U.coeff 1 := by
    rw [eg,coeff_add,coeff_C_mul,coeff_C,ite_eq_right (by decide),add_zero]
  change (small w.c w.s w.r*G).coeff 6 = _ ∧ (small w.c w.s w.r*G).coeff 5 = _ ∧
    (small w.c w.s w.r*G).coeff 3 = w.x*(w.s*U.coeff 1+w.r*U.coeff 2)
  simp only [small,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_mul]
  norm_num [h6,h5,h4,h3,h2,h1]
  exact ⟨by ring,by ring,by ring⟩

theorem actual_second_corrected_shift {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let z := {w with c:=0,s:=0,r:=0,u:=0}
    let T := sectionT Y w
    let P := secS Y w
    let Q := secS Y z
    let U := wbar (secV Y w) (secW Y w)
    let J := (lOf Y T).coeff 3-w.x*hOf Y T
    P.coeff 6 = Q.coeff 6+w.f*w.u-w.x*w.s ∧
    P.coeff 5 = Q.coeff 5+w.g*w.u-w.x*w.r ∧
    8*P.coeff 3-Y.coeff 29*P.coeff 6-Y.coeff 30*P.coeff 5 =
      (8*Q.coeff 3-Y.coeff 29*Q.coeff 6-Y.coeff 30*Q.coeff 5) +
      (8*J-Y.coeff 29*w.f-Y.coeff 30*w.g)*w.u +
      5*w.x*((8*w.a-3*Y.coeff 30)*w.r+(8*w.b-3*Y.coeff 29)*w.s) ∧
    P.coeff 3 = Q.coeff 3+J*w.u-w.x*(w.s*U.coeff 1+w.r*U.coeff 2) := by
  dsimp only
  let v := {w with c:=0,s:=0,r:=0}
  let z := {w with c:=0,s:=0,r:=0,u:=0}
  let Q := secS Y z
  let U := wbar (secV Y w) (secW Y w)
  let J := (lOf Y (sectionT Y w)).coeff 3-w.x*hOf Y (sectionT Y w)
  have h := u_displacement_slots hy v
  have h6 : (secS Y v).coeff 6=Q.coeff 6+w.f*w.u := h.1
  have h5 : (secS Y v).coeff 5=Q.coeff 5+w.g*w.u := h.2.1
  have h3 : (secS Y v).coeff 3=Q.coeff 3+J*w.u := h.2.2
  have hc := crossed_displacements Y w
  have e6 : (secS Y w).coeff 6=Q.coeff 6+w.f*w.u-w.x*w.s := by
    rw [small_displacement hy w _ (by decide),hc.1]
    exact congrArg (fun x => x-w.x*w.s) h6
  have e5 : (secS Y w).coeff 5=Q.coeff 5+w.g*w.u-w.x*w.r := by
    rw [small_displacement hy w _ (by decide),hc.2.1]
    exact congrArg (fun x => x-w.x*w.r) h5
  have e3 : (secS Y w).coeff 3=Q.coeff 3+J*w.u-w.x*(w.s*U.coeff 1+w.r*U.coeff 2) := by
    rw [small_displacement hy w _ (by decide),hc.2.2]
    exact congrArg (fun x => x-w.x*(w.s*U.coeff 1+w.r*U.coeff 2)) h3
  refine ⟨e6,e5,?_,e3⟩
  have hu := actual_second_wbar_high hy w
  have h2 : U.coeff 2 = 2*Y.coeff 30-5*w.a := hu.1
  have h1 : U.coeff 1 = 2*Y.coeff 29-5*w.b := hu.2
  rw [e6,e5,e3,h2,h1]
  unfold Q J z
  ring

#print axioms small_displacement
#print axioms crossed_displacements
#print axioms actual_second_corrected_shift
end
end MultiplicationBudget.BRowBridge
