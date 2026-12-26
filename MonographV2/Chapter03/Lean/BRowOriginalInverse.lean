import BRowReadInputs
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1200000

def origInput (z:AffineB.Labels R) := extract (AffineB.F z) z

def originalT (z:AffineB.Labels R) : R[X] :=
  let D:=AffineB.twelfth z
  let W:=origW z
  let w:=origInput z
  D - C w.t*W - small w.c w.s w.r

theorem originalT_agree (z:AffineB.Labels R) :
    sectionT (AffineB.F z) (origInput z) = originalT z ∧
    vOf (AffineB.F z) (originalT z)=origV z+C (2*(origInput z).t) ∧
    wOf (AffineB.F z) (originalT z)=origW z := by
  let Y:=AffineB.F z
  let D:=AffineB.twelfth z
  let w:=origInput z
  let V:=origV z
  let W:=origW z
  let P:=origP z
  let L:=origL z
  let T:=originalT z
  let E:=-C w.t*W-small w.c w.s w.r
  have hD:=AffineB.twelfth_top z
  have hY:=AffineB.F_top z
  have hW:=origW_center z
  have hE : E.natDegree≤4 := by
    unfold E
    rw [neg_mul]
    have h1 : (C w.t*W).natDegree≤4 := (natDegree_C_mul_le ..).trans hW.degree.le
    exact bound_sub_same (by rw [natDegree_neg];exact h1) ((small_bound _ _ _).trans (by decide))
  have hDT : D+E=T := by unfold E T originalT;change D+(-C w.t*W-small w.c w.s w.r)=D-C w.t*W-small w.c w.s w.r;ring
  have hTc : Centered T 12 := by rw [←hDT];exact hD.add (by omega)
  have hE4 : E.coeff 4=-w.t := by
    unfold E
    rw [neg_mul,coeff_sub,coeff_neg,coeff_C_mul,hW.top,coeff_eq_zero_above (small_bound _ _ _) (by decide)]
    ring
  have hTV : vOf Y T=V+C (2*w.t) := by
    have h1 := v_diff_coeff (k:=4) hY hD hE (by decide) (by decide)
    have h2 := v_diff_bound (k:=4) hY hD hE (by decide)
    change (vOf Y (D+E)).coeff (4-4)=(vOf Y D).coeff (4-4)-2*E.coeff 4 at h1
    change (vOf Y (D+E)-vOf Y D).natDegree≤4-4 at h2
    rw [hDT,hE4] at h1
    rw [hDT] at h2
    change (vOf Y T).coeff 0=V.coeff 0-2*(-w.t) at h1
    change (vOf Y T-V).natDegree≤0 at h2
    have he : vOf Y T-V=C (2*w.t) := by
      ext j;by_cases hj:j=0
      · subst j;rw [coeff_sub,coeff_C_zero];linear_combination h1
      · rw [coeff_eq_zero_above h2 (by omega),coeff_C,ite_eq_right hj]
    linear_combination he
  have hTW : wOf Y T=W := by
    have H:=w_diff_eq (k:=4) hY hD hE (by decide)
    change wOf Y (D+E)=W at H;rw [hDT] at H;exact H
  have hTL7 : (lOf Y T).coeff 7=0 := by
    have hh:=l_diff_bound (k:=4) hY hD hE (by decide)
    change (lOf Y (D+E)-L).natDegree≤4 at hh
    rw [hDT] at hh
    have hz:=coeff_eq_zero_above hh (by decide : 4<7)
    rw [coeff_sub,sub_eq_zero,(orig_corr (z:=z)).2.1] at hz
    exact hz
  have hD_factor : dFactor T (wOf Y T) w.t w.c w.s w.r=D := by
    rw [hTW]
    unfold dFactor
    rw [←hDT]
    unfold E small
    ring
  obtain ⟨_,_,hL6,hL5,hP11,hP10,hP9⟩:=gauge_shift hY hTc hTL7 w.t w.c w.s w.r
  change (lOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 6=(lOf Y T).coeff 6 at hL6
  change (lOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 5=(lOf Y T).coeff 5 at hL5
  change (pOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 11=(pOf Y T).coeff 11 at hP11
  change (pOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 10=(pOf Y T).coeff 10-2*w.s at hP10
  change (pOf Y (dFactor T (wOf Y T) w.t w.c w.s w.r)).coeff 9=(pOf Y T).coeff 9-2*w.r at hP9
  rw [hD_factor] at hL6 hL5 hP11 hP10 hP9
  have hH : hOf Y T=hVW V W := by unfold hOf hVW;rw [hTV,hTW];simp
  have ha : w.a=D.coeff 10 := rfl
  have hb : w.b=D.coeff 9 := rfl
  have hd : w.d=D.coeff 8 := rfl
  have hf : w.f=L.coeff 6 := rfl
  have hg : w.g=L.coeff 5 := rfl
  have hx : w.x=z 5 := rfl
  have ht0 : w.t=D.coeff 4 := rfl
  have hc : w.c=D.coeff 0-w.t*W.coeff 0 := rfl
  have hs : w.s=half (-P.coeff 10) := rfl
  have hr : w.r=half (V.coeff 6*P.coeff 11-P.coeff 9) := rfl
  have hh (j:ℕ) (hj:4<j) : T.coeff j=D.coeff j := by rw [←hDT,coeff_add,coeff_eq_zero_above hE hj,add_zero]
  have h4 : T.coeff 4=0 := by rw [←hDT,coeff_add,hE4,ht0];ring
  have h0 : T.coeff 0=0 := by
    unfold T originalT
    change (D-C w.t*W-small w.c w.s w.r).coeff 0=0
    simp only [coeff_sub,coeff_C_mul,small,coeff_add,coeff_X_pow,coeff_X,coeff_C]
    norm_num [hc]
  have h11 : (pOf Y T).coeff 11=w.x*hOf Y T := by
    rw [←hP11,hH,hx];exact (orig_corr (z:=z)).2.2
  have h10 : (pOf Y T).coeff 10=0 := by
    change P.coeff 10=(pOf Y T).coeff 10-2*w.s at hP10
    rw [hs,two_half] at hP10
    linear_combination -hP10
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*w.x*hOf Y T := by
    change P.coeff 9=(pOf Y T).coeff 9-2*w.r at hP9
    rw [hr,two_half] at hP9
    rw [hTV,coeff_add,coeff_C,ite_eq_right (by decide),add_zero,mul_assoc,←h11,←hP11]
    change (pOf Y T).coeff 9=V.coeff 6*P.coeff 11
    linear_combination -hP9
  have H : SectionOK Y w T := ⟨hTc,(hh _ (by decide)).trans ha.symm,(hh _ (by decide)).trans hb.symm,
    (hh _ (by decide)).trans hd.symm,h4,h0,hTL7,hL6.symm.trans hf.symm,hL5.symm.trans hg.symm,h11,h10,h9⟩
  exact ⟨section_agrees hY w H,hTV,hTW⟩

#print axioms originalT_agree
end
end MultiplicationBudget.BRowBridge
