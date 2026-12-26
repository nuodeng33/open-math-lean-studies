import BRowFactors
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1000000

omit [Algebra ℚ R] in
/-- Original high-degree cancellation, before imposing any of eleven rows. -/
theorem section_factor_residual {Y T : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (ht : SectionOK Y w T) :
    let V:=vOf Y T
    let W:=wOf Y T
    let D:=dFactor T W w.t w.c w.s w.r
    let C8:=cFactor V W w.x w.u
    let E:=Y-D*D*C8-C w.x*D*C8*C8
    E.natDegree≤24 ∧ E.coeff 23=0 := by
  dsimp only
  let V:=vOf Y T
  let W:=wOf Y T
  let D:=dFactor T W w.t w.c w.s w.r
  let C8:=cFactor V W w.x w.u
  let B:=lowCorr V W w.x w.u
  let E:=D-T
  let L:=lOf Y T
  let P:=pOf Y T
  let K:=V-W*wbar V W
  have hv:=v_top hy ht.cent
  have hw:=w_top hy ht.cent
  have hd:=dFactor_center ht.cent hw w.t w.c w.s w.r
  have hc:=cFactor_center (W:=W) hv w.x w.u
  have hB:=lowCorr_bound V W w.x w.u
  have hB3:=lowCorr_prev V W w.x w.u
  have hE:=dFactor_delta_bound (T:=T) hw w.t w.c w.s w.r
  have hE3:=dFactor_delta_prev (T:=T) hw w.t w.c w.s w.r
  change B.natDegree≤4 at hB
  change E.natDegree≤4 at hE
  have hL:=l_bound hy ht.cent
  have hL6 : L.natDegree≤6 := degree_drop_of_coeff (show L.natDegree≤7 by exact Nat.le_of_lt_succ hL) ht.L7 (by decide)
  have hP:=p_bound (Y:=Y) ht.cent
  have hR:=rem_bound (p:=Y) ht.cent.monic ht.cent.degree (by decide : 0<12)
  have hWB:=wbar_bound V W
  obtain ⟨hK,hK3⟩:=wbar_mul_slots hv hw
  have hd_eq : D= T+E := by dsimp only [E];ring
  have hc_eq : C8=V-B := rfl
  have hTeq : T=V*W+L := by
    have h := (modByMonic_add_div T V).symm
    change T=L+V*W at h
    rw [h,add_comm]
  have hprod : (V*K).natDegree≤12 := natDegree_mul_le.trans (by change (vOf Y T).natDegree+K.natDegree≤12; rw [hv.degree]; exact Nat.add_le_add_left hK 8)
  have hprod2 : (V*B).natDegree≤12 := natDegree_mul_le.trans (by change (vOf Y T).natDegree+B.natDegree≤12; rw [hv.degree];exact Nat.add_le_add_left hB 8)
  have hVB11 : (V*B).coeff 11=0 := by
    rw [show (11:ℕ)=8+4-1 by decide,coeff_mul_next_bound hv.degree.le hB (by decide) (by decide),
      hv.top,hv.prev (by decide),hB3]
    simp
  have hVK11 : (V*K).coeff 11=hVW V W := by
    rw [show (11:ℕ)=8+4-1 by decide,coeff_mul_next_bound hv.degree.le hK (by decide) (by decide),
      hv.top,hv.prev (by decide),hK3]
    simp
    rfl
  have hBB : (B*B).natDegree≤8 := natDegree_mul_le.trans (by omega)
  have hLE : (L+E).natDegree≤6 := bound_add_same hL6 (hE.trans (by decide))
  have hLEW : ((L+E)*wbar V W).natDegree≤10 := natDegree_mul_le.trans (by omega)
  have hCdiff : C8*C8-D*wbar V W =
      V*K - V*B - V*B + B*B - (L+E)*wbar V W := by
    conv_lhs => rw [hc_eq,hd_eq,hTeq]
    unfold K
    ring
  have hCdiff_degree : (C8*C8-D*wbar V W).natDegree≤12 := by
    rw [hCdiff]
    exact bound_sub_same (bound_add_same (bound_sub_same (bound_sub_same hprod hprod2) hprod2) (hBB.trans (by decide))) (hLEW.trans (by decide))
  have hCdiff_11 : (C8*C8-D*wbar V W).coeff 11=hVW V W := by
    rw [hCdiff,coeff_sub,coeff_add,coeff_sub,coeff_sub,hVK11,hVB11,
      coeff_eq_zero_above hBB (by decide),coeff_eq_zero_above hLEW (by decide)]
    ring
  let Q:=D*B-C w.x*C8*C8
  have hQ : Q = C w.u*D-C w.x*(C8*C8-D*wbar V W) := by
    unfold Q B lowCorr
    ring
  have hQdeg : Q.natDegree≤12 := by
    rw [hQ]
    exact bound_sub_same ((natDegree_C_mul_le ..).trans hd.degree.le) ((natDegree_C_mul_le ..).trans hCdiff_degree)
  have hQ11 : Q.coeff 11 = -w.x*hVW V W := by
    rw [hQ,coeff_sub,coeff_C_mul,coeff_C_mul,hd.prev (by decide),hCdiff_11]
    ring
  let S:=D*D-T*T
  have hS : S.natDegree≤16 := by
    have hh := square_diff_bound (k:=4) ht.cent hE (by decide)
    rw [←hd_eq] at hh
    exact hh
  have hS15 : S.coeff 15=0 := by
    have heq : S=T*E+T*E+E*E := by unfold S;rw [hd_eq];ring
    have he2 : (E*E).natDegree≤8 := natDegree_mul_le.trans (by omega)
    have hTE : (T*E).coeff 15=0 := by
      rw [show (15:ℕ)=12+4-1 by decide,coeff_mul_next_bound ht.cent.degree.le hE (by decide) (by decide),ht.cent.top,ht.cent.prev (by decide),hE3]
      simp
    rw [heq,coeff_add,coeff_add,hTE,coeff_eq_zero_above he2 (by decide)]
    ring
  have hSV : (S*V).natDegree≤24 := natDegree_mul_le.trans (by change S.natDegree+(vOf Y T).natDegree≤24;rw [hv.degree];omega)
  have hSV23 : (S*V).coeff 23=0 := by
    rw [show (23:ℕ)=16+8-1 by decide,coeff_mul_next_bound hS hv.degree.le (by decide) (by decide),
      hv.prev (by decide),hv.top,hS15]
    simp
  have hDQ : (D*Q).natDegree≤24 := natDegree_mul_le.trans (by rw [hd.degree];omega)
  have hDQ23 : (D*Q).coeff 23= -w.x*hVW V W := by
    rw [show (23:ℕ)=12+12-1 by decide,coeff_mul_next_bound hd.degree.le hQdeg (by decide) (by decide),
      hd.top,hd.prev (by decide),hQ11];ring
  have hTP : (T*P).natDegree≤23 := natDegree_mul_le.trans (by rw [ht.cent.degree];change 12+(pOf Y T).natDegree≤23;omega)
  have hTP23 : (T*P).coeff 23=w.x*hVW V W := by
    rw [show (23:ℕ)=12+11 by decide,high_coeff_mul ht.cent.degree.le (Nat.le_of_lt_succ hP),ht.cent.top,one_mul]
    exact ht.P11
  have hOut : Y-D*D*C8-C w.x*D*C8*C8=D*Q - S*V + T*P + Y%ₘT := by
    have he := (v_decompose Y T).symm
    conv_lhs => rw [he]
    change Y %ₘ T + T*P + T*T*V - D*D*C8-C w.x*D*C8*C8 = _
    unfold Q S
    rw [hc_eq]
    ring
  change (Y-D*D*C8-C w.x*D*C8*C8).natDegree≤24 ∧ (Y-D*D*C8-C w.x*D*C8*C8).coeff 23=0
  rw [hOut]
  refine ⟨bound_add_same (bound_add_same (bound_sub_same hDQ hSV) (hTP.trans (by decide))) (by omega),?_⟩
  rw [coeff_add,coeff_add,coeff_sub,hDQ23,hSV23,hTP23,coeff_eq_zero_of_natDegree_lt (by omega : (Y%ₘT).natDegree<23)]
  ring

#print axioms section_factor_residual
end
end MultiplicationBudget.BRowBridge
