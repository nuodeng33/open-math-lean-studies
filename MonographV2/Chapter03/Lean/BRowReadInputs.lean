import BRowGaugeShift
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1000000

def extract (Y:R[X]) (z:AffineB.Labels R) : RowInput R :=
  let D:=AffineB.twelfth z
  let C8:=AffineB.octic z
  let V:=vOf Y D
  let W:=wOf Y D
  let L:=lOf Y D
  let P:=pOf Y D
  let t:=D.coeff 4
  ⟨D.coeff 10,D.coeff 9,D.coeff 8,L.coeff 6,L.coeff 5,z 5,t,
    V.coeff 0+2*t-C8.coeff 0,D.coeff 0-t*W.coeff 0,half (-P.coeff 10),
    half (V.coeff 6*P.coeff 11-P.coeff 9)⟩

omit [CommRing R] [Nontrivial R] [Algebra ℚ R] in
@[ext] theorem rowInput_ext {a b:RowInput R}
    (ha:a.a=b.a) (hb:a.b=b.b) (hd:a.d=b.d) (hf:a.f=b.f) (hg:a.g=b.g)
    (hx:a.x=b.x) (ht:a.t=b.t) (hu:a.u=b.u) (hc:a.c=b.c) (hs:a.s=b.s) (hr:a.r=b.r) : a=b := by
  cases a;cases b;simp_all

omit [Nontrivial R] in
lemma half_two (x:R) : half (2*x)=x := by
  have h:=two_half x
  unfold half at *
  linear_combination h

lemma secD_low_slots (Y:R[X]) (w:RowInput R) (hy:Centered Y 32) :
    (secD Y w).coeff 4=w.t ∧ (secD Y w).coeff 0=w.c+w.t*(secW Y w).coeff 0 := by
  have hw:=w_top hy (section_center Y w)
  obtain ⟨_,_,_,h4,h0⟩:=sectionT_high Y w
  unfold secD dFactor
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num [h4,h0,hw.top,secW]
  ring

omit [Nontrivial R] in
lemma secC_constant (Y:R[X]) (w:RowInput R) :
    (secC Y w).coeff 0=(secV Y w).coeff 0-w.u := by
  unfold secC cFactor lowCorr wbar
  simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

lemma clear_quotients {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    let clean:=AffineB.F (recover Y w)
    let D:=secD Y w
    vOf clean D=vOf Y D ∧ wOf clean D=wOf Y D ∧ lOf clean D=lOf Y D ∧
      (pOf clean D).coeff 11=(pOf Y D).coeff 11 ∧
      (pOf clean D).coeff 10=(pOf Y D).coeff 10 ∧
      (pOf clean D).coeff 9=(pOf Y D).coeff 9 := by
  dsimp only
  let clean:=AffineB.F (recover Y w)
  let D:=secD Y w
  let S:=spillS (secS Y w)
  let Q:=spillR (secRsub Y w)
  have he := recover_correct hy w
  change Y-clean=D*S+Q at he
  have hclean : clean=Y-D*S-Q := by linear_combination -he
  have hd:=secD_center hy w
  have hS : S.natDegree≤7 := by unfold S spillS;compute_degree!
  have hQ : Q.natDegree≤11 := by unfold Q spillR;compute_degree!
  have hSD : S /ₘ D=0 := (divByMonic_eq_zero_iff hd.monic).2 (degree_lt_of_bound hS hd.monic hd.degree (by decide))
  have hQD : Q /ₘ D=0 := (divByMonic_eq_zero_iff hd.monic).2 (degree_lt_of_bound hQ hd.monic hd.degree (by decide))
  have hSM : S %ₘ D = S := (modByMonic_eq_self_iff hd.monic).2 (degree_lt_of_bound hS hd.monic hd.degree (by decide))
  have hq : clean /ₘ D=Y /ₘ D-S := by
    rw [hclean,sub_divByMonic,sub_divByMonic,mul_divByMonic_cancel_left _ hd.monic,hQD,sub_zero]
  have hV : vOf clean D=vOf Y D := by unfold vOf;rw [hq,sub_divByMonic,hSD,sub_zero]
  have hP : pOf clean D=pOf Y D-S := by unfold pOf;rw [hq,sub_modByMonic,hSM]
  refine ⟨hV,?_,?_,?_,?_,?_⟩
  · unfold wOf;rw [hV]
  · unfold lOf;rw [hV]
  all_goals rw [hP,coeff_sub,coeff_eq_zero_above hS (by decide),sub_zero]

/-- For arbitrary 42 inputs, cleaning the eleven spills and reading the
actual 31-coordinate output recovers all original 11 coordinates. -/
theorem extract_recover {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    extract (AffineB.F (recover Y w)) (recover Y w)=w := by
  let T:=sectionT Y w
  let C8:=secC Y w
  let D:=secD Y w
  let V:=secV Y w
  let W:=secW Y w
  let Yc:=AffineB.F (recover Y w)
  have hc : AffineB.octic (recover Y w)=C8 := pack_octic (secC_center hy w)
  have hd : AffineB.twelfth (recover Y w)=D :=
    pack_twelfth (secD_center hy w) (secD_seventh hy w)
  have hx : recover Y w 5=w.x := rfl
  have ht:=sectionT_ok hy w
  obtain ⟨hV,hW,hL6,hL5,hP11,hP10,hP9⟩:=gauge_shift hy ht.cent ht.L7 w.t w.c w.s w.r
  change vOf Y D=V-C (2*w.t) at hV
  change wOf Y D=W at hW
  change (lOf Y D).coeff 6=(lOf Y T).coeff 6 at hL6
  change (lOf Y D).coeff 5=(lOf Y T).coeff 5 at hL5
  change (pOf Y D).coeff 11=(pOf Y T).coeff 11 at hP11
  change (pOf Y D).coeff 10=(pOf Y T).coeff 10-2*w.s at hP10
  change (pOf Y D).coeff 9=(pOf Y T).coeff 9-2*w.r at hP9
  obtain ⟨hcV,hcW,hcL,hcP11,hcP10,hcP9⟩:=clear_quotients hy w
  change vOf Yc D=vOf Y D at hcV
  change wOf Yc D=wOf Y D at hcW
  change lOf Yc D=lOf Y D at hcL
  change (pOf Yc D).coeff 11=(pOf Y D).coeff 11 at hcP11
  change (pOf Yc D).coeff 10=(pOf Y D).coeff 10 at hcP10
  change (pOf Yc D).coeff 9=(pOf Y D).coeff 9 at hcP9
  obtain ⟨ht4,ht0⟩:=secD_low_slots Y w hy
  change D.coeff 4=w.t at ht4
  change D.coeff 0=w.c+w.t*W.coeff 0 at ht0
  have hh (j:ℕ) (hj:4<j) : D.coeff j=T.coeff j := dFactor_high (w_top hy ht.cent) _ _ _ _ hj
  apply rowInput_ext
  · change (AffineB.twelfth (recover Y w)).coeff 10=w.a;rw [hd,hh _ (by decide),ht.a]
  · change (AffineB.twelfth (recover Y w)).coeff 9=w.b;rw [hd,hh _ (by decide),ht.b]
  · change (AffineB.twelfth (recover Y w)).coeff 8=w.d;rw [hd,hh _ (by decide),ht.d]
  · change (lOf Yc (AffineB.twelfth (recover Y w))).coeff 6=w.f;rw [hd,hcL,hL6,ht.L6]
  · change (lOf Yc (AffineB.twelfth (recover Y w))).coeff 5=w.g;rw [hd,hcL,hL5,ht.L5]
  · exact hx
  · change (AffineB.twelfth (recover Y w)).coeff 4=w.t;rw [hd,ht4]
  · change (vOf Yc (AffineB.twelfth (recover Y w))).coeff 0+2*(AffineB.twelfth (recover Y w)).coeff 4-(AffineB.octic (recover Y w)).coeff 0=w.u
    rw [hd,hc,hcV,hV,ht4,coeff_sub,coeff_C_zero,secC_constant]
    change V.coeff 0-2*w.t+2*w.t-(V.coeff 0-w.u)=w.u
    ring
  · change (AffineB.twelfth (recover Y w)).coeff 0-(AffineB.twelfth (recover Y w)).coeff 4*(wOf Yc (AffineB.twelfth (recover Y w))).coeff 0=w.c
    rw [hd,ht0,ht4,hcW,hW];ring
  · change half (-(pOf Yc (AffineB.twelfth (recover Y w))).coeff 10)=w.s
    rw [hd,hcP10,hP10,ht.P10]
    rw [show -(0-2*w.s)=2*w.s by ring,half_two]
  · change half ((vOf Yc (AffineB.twelfth (recover Y w))).coeff 6*(pOf Yc (AffineB.twelfth (recover Y w))).coeff 11-(pOf Yc (AffineB.twelfth (recover Y w))).coeff 9)=w.r
    rw [hd,hcV,hV,coeff_sub,coeff_C,ite_eq_right (by decide),sub_zero,hcP11,hP11,hcP9,hP9,ht.P11,ht.P9]
    change half (V.coeff 6*(w.x*hOf Y T)-(V.coeff 6*w.x*hOf Y T-2*w.r))=w.r
    rw [show V.coeff 6*(w.x*hOf Y T)-(V.coeff 6*w.x*hOf Y T-2*w.r)=2*w.r by ring,half_two]

#print axioms extract_recover
end
end MultiplicationBudget.BRowBridge
