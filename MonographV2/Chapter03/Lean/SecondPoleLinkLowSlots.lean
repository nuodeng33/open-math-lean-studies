import SecondPoleLinkHighExpansion
import SecondOriginalShiftError

/-! Three highest low rows under arbitrary quartic and quadratic
displacements. The cubic quotient below is formed after the dominant
term has been combined with the exact monic quotient. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem low_cubic_quotient {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7 = 0) (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let S := small c s r
    let E := C t*W+S
    let K := C (t^2)*W+C (2*t)*S
    let D := dFactor T W t c s r
    ∃ J : R[X], J.natDegree ≤ 3 ∧
      Y%ₘT-E*P-K*(E+L)+S*S*V=Y%ₘD+D*J := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let S := small c s r
  let E := C t*W+S
  let K := C (t^2)*W+C (2*t)*S
  let D := dFactor T W t c s r
  let N := Y%ₘT-E*P-K*(E+L)+S*S*V
  have hV : Centered V 8 := v_top hy ht
  have hW : Centered W 4 := w_top hy ht
  have hD : Centered D 12 := dFactor_center ht hW _ _ _ _
  have hS : S.natDegree ≤ 2 := small_bound _ _ _
  have hE : E.natDegree ≤ 4 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hW.degree.le) (by omega)
  have hK : K.natDegree ≤ 4 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hW.degree.le)
      ((natDegree_C_mul_le ..).trans (by omega))
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have hP : P.natDegree ≤ 11 := Nat.le_of_lt_succ (p_bound ht)
  have hR : (Y%ₘT).natDegree < 12 := rem_bound ht.monic ht.degree (by decide)
  have h₁ : (E*P).natDegree ≤ 15 := natDegree_mul_le.trans (by omega)
  have h₂ : (K*(E+L)).natDegree ≤ 15 := by
    have he : (E+L).natDegree ≤ 6 := bound_add_same (by omega) hL
    exact natDegree_mul_le.trans (by omega)
  have h₃ : (S*S*V).natDegree ≤ 15 := by
    have hs : (S*S).natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by rw [hV.degree];omega)
  have hN : N.natDegree ≤ 15 :=
    bound_add_same (bound_sub_same (bound_sub_same (by omega) h₁) h₂) h₃
  have ht' : T=L+V*W := (modByMonic_add_div _ _).symm
  have hd : D=T+E := by unfold D dFactor E S small;ring
  have he : E*E*V-S*S*V=K*(T-L) := by
    rw [ht']
    unfold E K
    rw [map_pow,map_mul,map_ofNat]
    ring
  have hY : Y%ₘT+T*P+T*T*V=Y := v_decompose Y T
  have hdec : Y = N+D*((D-2*E)*V+P+K) := by
    unfold N
    rw [hd]
    linear_combination he-hY
  have hrem : Y%ₘD=N%ₘD := by
    conv_lhs => rw [hdec]
    rw [add_modByMonic,self_mul_modByMonic hD.monic,add_zero]
  refine ⟨N/ₘD,?_,?_⟩
  · rw [natDegree_divByMonic _ hD.monic,hD.degree]
    omega
  change N=Y%ₘD+D*(N/ₘD)
  rw [hrem]
  exact (modByMonic_add_div _ _).symm

/-- Exact physical rows 4,5,6. The selected low slots are 11,10,9.
All unshifted P and V readouts here still refer to the section with x. -/
theorem three_low_slots {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7 = 0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let e := P.coeff 11
    let D := dFactor T W t c s r
    let Z := Y%ₘD
    let O := Y%ₘT
    Z.coeff 11 = O.coeff 11-t*(P.coeff 7-e*V.coeff 4)+s*e*W.coeff 2-c*e+2*s*r ∧
    Z.coeff 10 = O.coeff 10-t^2*L.coeff 6+2*c*s+r^2-W.coeff 2*s^2-
      s*(P.coeff 8-T.coeff 9*e)+r*W.coeff 2*e+
      t*(V.coeff 6*P.coeff 8-P.coeff 6+e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) ∧
    Z.coeff 9 = O.coeff 9-t^2*L.coeff 5+c*(2*r-V.coeff 6*e)-W.coeff 1*s^2+
      2*V.coeff 6*s*r-s*(P.coeff 7-e*T.coeff 8)-r*P.coeff 8+
      t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+r*e*T.coeff 9 ∧
    (let S := small c s r
     let E := C t*W+S
     let K := C (t^2)*W+C (2*t)*S
     Z=O-E*P-K*(E+L)+S*S*V-D*(C (-(t*e))*X^3+C (-(s*e))*X+
        C (s^2-t*(P.coeff 8-V.coeff 5*e)-r*e))) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let S := small c s r
  let E := C t*W+S
  let K := C (t^2)*W+C (2*t)*S
  let D := dFactor T W t c s r
  let O := Y%ₘT
  let Z := Y%ₘD
  have hV : Centered V 8 := v_top hy ht
  have hW : Centered W 4 := w_top hy ht
  have hD : Centered D 12 := dFactor_center ht hW _ _ _ _
  have hS : S.natDegree ≤ 2 := small_bound _ _ _
  have hSS : (S*S).natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
  have hE : E.natDegree ≤ 4 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hW.degree.le) (by omega)
  have hK : K.natDegree ≤ 4 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hW.degree.le)
      ((natDegree_C_mul_le ..).trans (by omega))
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have hP : P.natDegree ≤ 11 := Nat.le_of_lt_succ (p_bound ht)
  have hO : O.natDegree < 12 := rem_bound ht.monic ht.degree (by decide)
  have hZ : Z.natDegree < 12 := rem_bound hD.monic hD.degree (by decide)
  have hUL : (E+L).natDegree ≤ 6 := bound_add_same (by omega) hL
  have hKU : (K*(E+L)).natDegree ≤ 10 := natDegree_mul_le.trans (by omega)
  have hSSV : (S*S*V).natDegree ≤ 12 := natDegree_mul_le.trans (by rw [hV.degree];omega)
  obtain ⟨J,hJ,hdec⟩ := low_cubic_quotient hy ht hl t c s r
  change O-E*P-K*(E+L)+S*S*V=Z+D*J at hdec
  have row (j : ℕ) : O.coeff j-(E*P).coeff j-(K*(E+L)).coeff j+(S*S*V).coeff j=
      Z.coeff j+(D*J).coeff j := by
    have h := congrArg (fun p : R[X] => p.coeff j) hdec
    change (O-E*P-K*(E+L)+S*S*V).coeff j=(Z+D*J).coeff j at h
    rw [coeff_add,coeff_sub,coeff_sub,coeff_add] at h
    exact h
  have hVw : T=L+V*W := (modByMonic_add_div _ _).symm
  have hslot (j : ℕ) (hj : 6<j) : T.coeff j=(V*W).coeff j := by
    have h := congrArg (fun p : R[X] => p.coeff j) hVw
    change T.coeff j=(L+V*W).coeff j at h
    rwa [coeff_add,coeff_eq_zero_above hL hj,zero_add] at h
  have hA : T.coeff 10 = V.coeff 6+W.coeff 2 := by
    rw [hslot 10 (by decide), coeff_mul_top_two hV.degree.le hW.degree.le (by decide) (by decide),
      hV.top,hV.prev (by decide),hW.top]
    ring
  have hB : T.coeff 9 = V.coeff 5+W.coeff 1 := by
    rw [hslot 9 (by decide), coeff_mul_top_three hV.degree.le hW.degree.le (by decide) (by decide),
      hV.top,hV.prev (by decide),hW.top,hW.prev (by decide)]
    ring
  have hD₈ : T.coeff 8=V.coeff 4+W.coeff 0+V.coeff 6*W.coeff 2 := by
    rw [hslot 8 (by decide),coeff_mul_top_four hV.degree.le hW.degree.le (by decide) (by decide),
      hV.top,hV.prev (by decide),hW.top,hW.prev (by decide)]
    ring
  have s0 : S.coeff 0=c := by simp [S,small]
  have s1 : S.coeff 1=r := by simp [S,small,coeff_X_pow]
  have s2 : S.coeff 2=s := by simp [S,small,coeff_X_pow]
  have k4 : K.coeff 4=t^2 := by
    unfold K
    rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_eq_zero_above hS (by decide : 2<4),
      hW.top,mul_one,mul_zero,add_zero]
  have k3 : K.coeff 3=0 := by
    unfold K
    rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_eq_zero_above hS (by decide : 2<3),
      hW.prev (by decide),mul_zero,mul_zero,zero_add]
  have ku10 : (K*(E+L)).coeff 10=t^2*L.coeff 6 := by
    have h := high_coeff_mul hK hUL
    rw [k4,coeff_add,coeff_eq_zero_above hE (by decide : 4<6),zero_add] at h
    exact h
  have ku9 : (K*(E+L)).coeff 9=t^2*L.coeff 5 := by
    have h := coeff_mul_next_bound hK hUL (by decide) (by decide)
    rw [k4,k3,zero_mul,add_zero,coeff_add,coeff_eq_zero_above hE (by decide : 4<5),zero_add] at h
    exact h
  have e0 : E.coeff 0=t*W.coeff 0+c := by
    unfold E
    rw [coeff_add,coeff_C_mul,s0]
  have e1 : E.coeff 1=t*W.coeff 1+r := by
    unfold E
    rw [coeff_add,coeff_C_mul,s1]
  have e2 : E.coeff 2=t*W.coeff 2+s := by
    unfold E
    rw [coeff_add,coeff_C_mul,s2]
  have e3 : E.coeff 3=0 := by
    unfold E
    rw [coeff_add,coeff_C_mul,coeff_eq_zero_above hS (by decide : 2<3),hW.prev (by decide),mul_zero,zero_add]
  have e4 : E.coeff 4=t := by
    unfold E
    rw [coeff_add,coeff_C_mul,coeff_eq_zero_above hS (by decide : 2<4),hW.top,mul_one,add_zero]
  have ss1 : (S*S).coeff 1=2*c*r := by
    rw [coeff_window hS hS 1 (by decide)]
    change (0+S.coeff 0*S.coeff 1+S.coeff 1*S.coeff 0)=2*c*r
    rw [s0,s1]
    ring
  have ss2 : (S*S).coeff 2=r^2+2*s*c := by
    rw [coeff_window hS hS 2 (by decide)]
    change (0+S.coeff 0*S.coeff 2+S.coeff 1*S.coeff 1+S.coeff 2*S.coeff 0)=r^2+2*s*c
    rw [s0,s1,s2]
    ring
  have ss3 : (S*S).coeff 3=2*s*r := by
    rw [coeff_window hS hS 3 (by decide)]
    change (0+S.coeff 1*S.coeff 2+S.coeff 2*S.coeff 1)=2*s*r
    rw [s1,s2]
    ring
  have ss4 : (S*S).coeff 4=s^2 := by
    rw [coeff_window hS hS 4 (by decide)]
    change (0+S.coeff 2*S.coeff 2)=s^2
    rw [s2]
    ring
  have d6 : D.coeff 6=T.coeff 6 := dFactor_high hW _ _ _ _ (by decide)
  have d7 : D.coeff 7=T.coeff 7 := dFactor_high hW _ _ _ _ (by decide)
  have d8 : D.coeff 8=T.coeff 8 := dFactor_high hW _ _ _ _ (by decide)
  have d9 : D.coeff 9=T.coeff 9 := dFactor_high hW _ _ _ _ (by decide)
  have d10 : D.coeff 10=T.coeff 10 := dFactor_high hW _ _ _ _ (by decide)
  change P.coeff 10=0 at h10
  change P.coeff 9=V.coeff 6*P.coeff 11 at h9
  have r15 := row 15
  rw [coeff_window hE hP 15 (by decide),
    coeff_window hD.degree.le hJ 15 (by decide),
    coeff_eq_zero_above hKU (by decide : 10<15),
    coeff_eq_zero_above hSSV (by decide : 12<15),
    coeff_eq_zero_of_natDegree_lt (hO.trans_le (by decide : 12≤15)),
    coeff_eq_zero_of_natDegree_lt (hZ.trans_le (by decide : 12≤15))] at r15
  change 0-(0+E.coeff 4*P.coeff 11)-0+0=
    0+(0+D.coeff 12*J.coeff 3) at r15
  rw [e4,hD.top] at r15
  have r14 := row 14
  rw [coeff_window hE hP 14 (by decide),
    coeff_window hD.degree.le hJ 14 (by decide),
    coeff_eq_zero_above hKU (by decide : 10<14),
    coeff_eq_zero_above hSSV (by decide : 12<14),
    coeff_eq_zero_of_natDegree_lt (hO.trans_le (by decide : 12≤14)),
    coeff_eq_zero_of_natDegree_lt (hZ.trans_le (by decide : 12≤14))] at r14
  change 0-(0+E.coeff 3*P.coeff 11+E.coeff 4*P.coeff 10)-0+0=
    0+(0+D.coeff 11*J.coeff 3+D.coeff 12*J.coeff 2) at r14
  rw [e3,e4,hD.prev (by decide),hD.top,h10] at r14
  have r13 := row 13
  rw [coeff_window hE hP 13 (by decide),
    coeff_window hD.degree.le hJ 13 (by decide),
    coeff_eq_zero_above hKU (by decide : 10<13),
    coeff_eq_zero_above hSSV (by decide : 12<13),
    coeff_eq_zero_of_natDegree_lt (hO.trans_le (by decide : 12≤13)),
    coeff_eq_zero_of_natDegree_lt (hZ.trans_le (by decide : 12≤13))] at r13
  change 0-(0+E.coeff 2*P.coeff 11+E.coeff 3*P.coeff 10+E.coeff 4*P.coeff 9)-0+0=
    0+(0+D.coeff 10*J.coeff 3+D.coeff 11*J.coeff 2+D.coeff 12*J.coeff 1) at r13
  rw [e2,e3,e4,d10,hD.prev (by decide),hD.top,h10,h9] at r13
  have r12 := row 12
  rw [coeff_window hE hP 12 (by decide),
    coeff_window hD.degree.le hJ 12 (by decide),
    coeff_eq_zero_above hKU (by decide : 10<12),
    coeff_window hSS hV.degree.le 12 (by decide),
    coeff_eq_zero_of_natDegree_lt (hO.trans_le (by decide : 12≤12)),
    coeff_eq_zero_of_natDegree_lt (hZ.trans_le (by decide : 12≤12))] at r12
  change 0-(0+E.coeff 1*P.coeff 11+E.coeff 2*P.coeff 10+E.coeff 3*P.coeff 9+E.coeff 4*P.coeff 8)-0+(0+(S*S).coeff 4*V.coeff 8)=
    0+(0+D.coeff 9*J.coeff 3+D.coeff 10*J.coeff 2+D.coeff 11*J.coeff 1+D.coeff 12*J.coeff 0) at r12
  rw [ss4,hV.top,e1,e2,e3,e4,d9,d10,hD.prev (by decide),hD.top,h10,h9] at r12
  have r11 := row 11
  rw [coeff_window hE hP 11 (by decide),
    coeff_window hD.degree.le hJ 11 (by decide),
    coeff_eq_zero_above hKU (by decide : 10<11),
    coeff_window hSS hV.degree.le 11 (by decide)] at r11
  change O.coeff 11-(0+E.coeff 0*P.coeff 11+E.coeff 1*P.coeff 10+E.coeff 2*P.coeff 9+E.coeff 3*P.coeff 8+E.coeff 4*P.coeff 7)-0+(0+(S*S).coeff 3*V.coeff 8+(S*S).coeff 4*V.coeff 7)=
    Z.coeff 11+(0+D.coeff 8*J.coeff 3+D.coeff 9*J.coeff 2+D.coeff 10*J.coeff 1+D.coeff 11*J.coeff 0) at r11
  rw [ss3,ss4,hV.top,hV.prev (by decide),e0,e1,e2,e3,e4,d8,d9,d10,hD.prev (by decide),h10,h9] at r11
  have r10 := row 10
  rw [coeff_window hE hP 10 (by decide),
    coeff_window hD.degree.le hJ 10 (by decide),
    ku10,
    coeff_window hSS hV.degree.le 10 (by decide)] at r10
  change O.coeff 10-(0+E.coeff 0*P.coeff 10+E.coeff 1*P.coeff 9+E.coeff 2*P.coeff 8+E.coeff 3*P.coeff 7+E.coeff 4*P.coeff 6)-t^2*L.coeff 6+(0+(S*S).coeff 2*V.coeff 8+(S*S).coeff 3*V.coeff 7+(S*S).coeff 4*V.coeff 6)=
    Z.coeff 10+(0+D.coeff 7*J.coeff 3+D.coeff 8*J.coeff 2+D.coeff 9*J.coeff 1+D.coeff 10*J.coeff 0) at r10
  rw [ss2,ss3,ss4,hV.top,hV.prev (by decide),e0,e1,e2,e3,e4,d7,d8,d9,d10,h10,h9] at r10
  have r9 := row 9
  rw [coeff_window hE hP 9 (by decide),
    coeff_window hD.degree.le hJ 9 (by decide),
    ku9,
    coeff_window hSS hV.degree.le 9 (by decide)] at r9
  change O.coeff 9-(0+E.coeff 0*P.coeff 9+E.coeff 1*P.coeff 8+E.coeff 2*P.coeff 7+E.coeff 3*P.coeff 6+E.coeff 4*P.coeff 5)-t^2*L.coeff 5+(0+(S*S).coeff 1*V.coeff 8+(S*S).coeff 2*V.coeff 7+(S*S).coeff 3*V.coeff 6+(S*S).coeff 4*V.coeff 5)=
    Z.coeff 9+(0+D.coeff 6*J.coeff 3+D.coeff 7*J.coeff 2+D.coeff 8*J.coeff 1+D.coeff 9*J.coeff 0) at r9
  rw [ss1,ss2,ss3,ss4,hV.top,hV.prev (by decide),e0,e1,e2,e3,e4,d6,d7,d8,d9,h9] at r9
  have j3 : J.coeff 3= -(t*P.coeff 11) := by linear_combination -r15
  have j2 : J.coeff 2=0 := by linear_combination -r14
  have j1 : J.coeff 1= -(s*P.coeff 11) := by
    rw [j3,hA] at r13
    linear_combination -r13
  have j0 : J.coeff 0=s^2-t*(P.coeff 8-V.coeff 5*P.coeff 11)-r*P.coeff 11 := by
    rw [j3,j2,hB] at r12
    linear_combination -r12
  rw [j0,j1,j2,j3,hA,hD₈] at r11
  rw [j0,j1,j2,j3,hA] at r10
  rw [j0,j1,j2,j3,hB] at r9
  have hJ' : J=C (-(t*P.coeff 11))*X^3+C (-(s*P.coeff 11))*X+
      C (s^2-t*(P.coeff 8-V.coeff 5*P.coeff 11)-r*P.coeff 11) := by
    ext j
    by_cases k0 : j=0
    · subst j
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,j0]
      norm_num
    by_cases k1 : j=1
    · subst j
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,j1]
      norm_num
    by_cases k2 : j=2
    · subst j
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,j2]
      norm_num
    by_cases k3 : j=3
    · subst j
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,j3]
      norm_num
    rw [coeff_eq_zero_above hJ (by omega : 3<j)]
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,ite_eq_right k0,ite_eq_right k1,
      ite_eq_right k3,mul_zero,zero_add]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -r11
  · rw [hA]
    linear_combination -r10
  · rw [hB]
    linear_combination -r9
  rw [hJ'] at hdec
  exact (eq_sub_of_add_eq hdec.symm)

#print axioms low_cubic_quotient
#print axioms three_low_slots
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
