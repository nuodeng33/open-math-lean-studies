import BRowInputSource
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1200000

def origV (z:AffineB.Labels R) := vOf (AffineB.F z) (AffineB.twelfth z)
def origW (z:AffineB.Labels R) := wOf (AffineB.F z) (AffineB.twelfth z)
def origL (z:AffineB.Labels R) := lOf (AffineB.F z) (AffineB.twelfth z)
def origP (z:AffineB.Labels R) := pOf (AffineB.F z) (AffineB.twelfth z)

omit [Algebra ℚ R] in
lemma origV_center (z:AffineB.Labels R) : Centered (origV z) 8 :=
  v_top (AffineB.F_top z) (AffineB.twelfth_top z)
omit [Algebra ℚ R] in
lemma origW_center (z:AffineB.Labels R) : Centered (origW z) 4 :=
  w_top (AffineB.F_top z) (AffineB.twelfth_top z)

omit [Algebra ℚ R] in
lemma orig_corr {z:AffineB.Labels R} :
    origV z=AffineB.octic z+lowCorr (origV z) (origW z) (z 5) ((origV z).coeff 0-(AffineB.octic z).coeff 0) ∧
      (origL z).coeff 7 = 0 ∧ (origP z).coeff 11 = (z 5)*hVW (origV z) (origW z) := by
  let C8:=AffineB.octic z
  let D:=AffineB.twelfth z
  let V:=origV z
  let W:=origW z
  let Wc:=D /ₘ C8
  let Lc:=D %ₘ C8
  obtain ⟨q,hV⟩:=orig_vd_formula (z:=z)
  change V=C8+lowCorr C8 Wc (z 5) q at hV
  let B:=lowCorr C8 Wc (z 5) q
  have hV' : V=C8+B := hV
  have hB:=lowCorr_bound C8 Wc (z 5) q
  change B.natDegree≤4 at hB
  have hB3:=lowCorr_prev C8 Wc (z 5) q
  have hC:=AffineB.octic_top z
  have hD:=AffineB.twelfth_top z
  have hv:=origV_center z
  have hw:=origW_center z
  have hWc:=div_centered hD hC (by decide) (by decide)
  have hLc:=rem_bound (p:=D) hC.monic hC.degree (by decide : 0<8)
  have hLc6 : Lc.natDegree≤6 := degree_drop_of_coeff (Nat.le_of_lt_succ hLc) (orig_w_l7 z) (by decide)
  have hD_eq : D=C8*Wc+Lc := by rw [←modByMonic_add_div D C8,add_comm]
  have hD_eq' : D=V*Wc+(Lc-B*Wc) := by rw [hD_eq,hV'];ring
  have hWdiff : W-Wc=(Lc-B*Wc) /ₘ V := by
    have he:=congrArg (fun p:R[X]=>p /ₘ V) hD_eq'
    rw [add_divByMonic,mul_divByMonic_cancel_left _ hv.monic] at he
    change W=Wc+(Lc-B*Wc)/ₘ V at he
    rw [he];ring
  have hBW : (B*Wc).natDegree≤8 := natDegree_mul_le.trans (by rw [hWc.degree];omega)
  have hWdiff0 : (W-Wc).natDegree≤0 := by
    rw [hWdiff,natDegree_divByMonic _ hv.monic,hv.degree]
    have h:=bound_sub_same (hLc6.trans (by decide : 6≤8)) hBW
    omega
  have hWhigh (j:ℕ) (hj:0<j) : W.coeff j=Wc.coeff j := by
    have h:=coeff_eq_zero_above hWdiff0 hj
    rw [coeff_sub] at h
    exact sub_eq_zero.mp h
  have hVhigh (j:ℕ) (hj:4<j) : V.coeff j=C8.coeff j := by
    rw [hV',coeff_add,coeff_eq_zero_above hB hj,add_zero]
  have hV3 : V.coeff 3=C8.coeff 3 := by rw [hV',coeff_add,hB3,add_zero]
  have hbar : wbar V W=wbar C8 Wc := by
    unfold wbar
    rw [hVhigh 6 (by decide),hVhigh 5 (by decide),hWhigh 2 (by decide),hWhigh 1 (by decide)]
  have hh : hVW V W=hVW C8 Wc := by
    unfold hVW
    rw [hV3,hVhigh 6 (by decide),hVhigh 5 (by decide),hWhigh 2 (by decide),hWhigh 1 (by decide)]
  have hq : V.coeff 0-C8.coeff 0=q := by
    rw [hV']
    change (C8+lowCorr C8 Wc (z 5) q).coeff 0-C8.coeff 0=q
    simp [lowCorr,wbar,coeff_X_pow]
  have h1 : V=C8+lowCorr V W (z 5) (V.coeff 0-C8.coeff 0) := by
    rw [hq,lowCorr,hbar,← lowCorr];exact hV
  have h2 : (origL z).coeff 7=0 := by
    have hD1: D=V*W+origL z := by
      have he:=(modByMonic_add_div D V).symm
      change D=origL z+V*W at he
      rw [he,add_comm]
    have H:=congrArg (fun p:R[X]=>p.coeff 7) hD1
    have Hc:=congrArg (fun p:R[X]=>p.coeff 7) hD_eq
    rw [coeff_add,(VW_slots hv hw).2.2] at H
    rw [coeff_add,(VW_slots hC hWc).2.2,coeff_eq_zero_above hLc6 (by decide),add_zero] at Hc
    rw [hV3,hVhigh 6 (by decide),hVhigh 5 (by decide),hWhigh 1 (by decide),hWhigh 2 (by decide)] at H
    linear_combination Hc-H
  have h3 : (origP z).coeff 11=(z 5)*hVW V W := by
    let H:=C (z 5)*C8*C8+C8*AffineB.adj z+AffineB.term z
    have hP : origP z=H %ₘ D := (orig_vp_split (z:=z)).2
    have hQ : V=C8+H/ₘ D := (orig_vp_split (z:=z)).1
    have hQ' : H/ₘ D=B := by apply add_left_cancel (a:=C8);exact hQ.symm.trans hV'
    have hp : origP z=H-D*B := by rw [hP,modByMonic_eq_sub_mul_div,hQ']
    have hPB : origP z=C (z 5)*(C8*C8-D*wbar C8 Wc)+C8*AffineB.adj z+AffineB.term z-C q*D := by rw [hp];unfold H B lowCorr;ring
    have hU:=orig_adj_low z
    have hC_U : (C8*AffineB.adj z).coeff 11=0 := by
      rw [show (11:ℕ)=8+4-1 by decide,coeff_mul_next_bound hC.degree.le hU.1 (by decide) (by decide),
        hC.top,hC.prev (by decide),hU.2];simp
    rw [hPB,coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,(orig_csquare (z:=z)).2,hC_U,
      coeff_eq_zero_above (orig_term_low z).1 (by decide),hD.prev (by decide),hh]
    ring
  exact ⟨h1,h2,h3⟩

#print axioms orig_corr
end
end MultiplicationBudget.BRowBridge
