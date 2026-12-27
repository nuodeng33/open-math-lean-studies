import SecondPoleLinkCubicLow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R] [Nontrivial R]

/-- Slots needed by both divided-difference and tangent charts.
The quotient of P by V has degree zero at x=0. -/
theorem reciprocal_linear_slots {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h11 : (pOf Y T).coeff 11=0)
    (h10 : (pOf Y T).coeff 10=0) (h9 : (pOf Y T).coeff 9=0) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let L := lOf Y T
    let M := shiftR1 Q V U
    let N := shiftR2 Q V U
    let a := V.coeff 6-W.coeff 2
    let b := V.coeff 5-W.coeff 1
    let f := L.coeff 6
    let g := L.coeff 5
    let k := L.coeff 4-W.coeff 2*f
    M.coeff 6=L.coeff 2+a*L.coeff 4+b*g-V.coeff 4*f-V.coeff 5*g-V.coeff 6*k ∧
    M.coeff 5=L.coeff 1+a*L.coeff 3+b*L.coeff 4-V.coeff 3*f-V.coeff 4*g-V.coeff 5*k ∧
    M.coeff 3=a*L.coeff 1+b*L.coeff 2-V.coeff 1*f-V.coeff 2*g-V.coeff 3*k ∧
    N.coeff 3=(V.coeff 4-W.coeff 0-W.coeff 2*a)*V.coeff 3+
        b*(f-(V.coeff 2-W.coeff 0*a-W.coeff 1*b))+a*(g-(V.coeff 1-W.coeff 0*b)) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let D := V-W*U
  let K := U*L/ₘV
  let P := pOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  obtain ⟨hk,h2,h1,hH,hr⟩ := second_quadratic_split hy ht hl
  change K.natDegree≤2 at hk
  change K.coeff 2=L.coeff 6 at h2
  change K.coeff 1=L.coeff 5 at h1
  change shiftH1 Q V U=W*U+K at hH
  change shiftR2 Q V U=C (D.coeff 4)*V+U*(K-D) at hr
  have hd : (K-D).natDegree≤4 :=
    bound_sub_same (hk.trans (by decide : 2≤4)) (wbar_mul_slots hv hw).1
  have u0 : U.coeff 0=0 := by simp [U,wbar]
  have u1 : U.coeff 1=V.coeff 5-W.coeff 1 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have u2 : U.coeff 2=V.coeff 6-W.coeff 2 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have u3 : U.coeff 3=0 := hu.prev (by decide)
  have d4 : D.coeff 4=V.coeff 4-W.coeff 0-W.coeff 2*(V.coeff 6-W.coeff 2) := by
    rw [show D=V-W*U from rfl,coeff_sub,coeff_window hw.degree.le hu.degree.le 4 (by decide)]
    change V.coeff 4-(0+W.coeff 0*U.coeff 4+W.coeff 1*U.coeff 3+W.coeff 2*U.coeff 2+
      W.coeff 3*U.coeff 1+W.coeff 4*U.coeff 0)=_
    rw [hu.top,u3,u2,w3,u0]
    ring
  have d2 : D.coeff 2=V.coeff 2-W.coeff 0*(V.coeff 6-W.coeff 2)-
      W.coeff 1*(V.coeff 5-W.coeff 1) := by
    rw [show D=V-W*U from rfl,coeff_sub,coeff_window hw.degree.le hu.degree.le 2 (by decide)]
    change V.coeff 2-(0+W.coeff 0*U.coeff 2+W.coeff 1*U.coeff 1+W.coeff 2*U.coeff 0)=_
    rw [u2,u1,u0]
    ring
  have d1 : D.coeff 1=V.coeff 1-W.coeff 0*(V.coeff 5-W.coeff 1) := by
    rw [show D=V-W*U from rfl,coeff_sub,coeff_window hw.degree.le hu.degree.le 1 (by decide)]
    change V.coeff 1-(0+W.coeff 0*U.coeff 1+W.coeff 1*U.coeff 0)=_
    rw [u1,u0]
    ring
  have hP : P.natDegree≤8 := by
    have h₁₁ : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
    have h₁₀ : P.natDegree≤10 := degree_drop_of_coeff h₁₁ h11 (by decide)
    have h₉ : P.natDegree≤9 := degree_drop_of_coeff h₁₀ h10 (by decide)
    exact degree_drop_of_coeff h₉ h9 (by decide)
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have hK : K.coeff 0=L.coeff 4-W.coeff 2*L.coeff 6 := by
    have hrest : (U*L%ₘV).natDegree<8 := rem_bound hv.monic hv.degree (by decide)
    have he : U*L=U*L%ₘV+V*K := (modByMonic_add_div (U*L) V).symm
    have h := congrArg (fun p : R[X] => p.coeff 8) he
    change (U*L).coeff 8=(U*L%ₘV+V*K).coeff 8 at h
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt hrest,zero_add,
      coeff_window hu.degree.le hL 8 (by decide),coeff_window hv.degree.le hk 8 (by decide)] at h
    change 0+U.coeff 2*L.coeff 6+U.coeff 3*L.coeff 5+U.coeff 4*L.coeff 4=
      0+V.coeff 6*K.coeff 2+V.coeff 7*K.coeff 1+V.coeff 8*K.coeff 0 at h
    rw [u2,u3,hu.top,h2,show V.coeff 7=0 from hv.prev (by decide),hv.top] at h
    linear_combination -h
  have hQ : Q=P+V*T := by rw [mul_comm V T];exact (modByMonic_add_div Q T).symm
  have hT : T=L+V*W := (modByMonic_add_div T V).symm
  let c := (P/ₘV).coeff 0
  have h₀ : shiftH0 Q V=C c+T := by
    unfold shiftH0
    rw [hQ,add_divByMonic,mul_divByMonic_cancel_left _ hv.monic]
    congr 1
    have hc : (P/ₘV).natDegree≤0 := by
      rw [natDegree_divByMonic _ hv.monic,hv.degree];omega
    ext i
    by_cases hi : i=0
    · subst i;rw [coeff_C_zero]
    rw [coeff_eq_zero_above hc (by omega : 0 < i),coeff_C,ite_eq_right hi]
  have he : shiftR1 Q V U=C c*U+U*L-V*K := by
    have h : shiftR1 Q V U+V*shiftH1 Q V U=U*shiftH0 Q V := modByMonic_add_div _ _
    rw [h₀,hH,hT] at h
    linear_combination h
  change
    let M := shiftR1 Q V U
    let N := shiftR2 Q V U
    let a := V.coeff 6-W.coeff 2
    let b := V.coeff 5-W.coeff 1
    let f := L.coeff 6
    let g := L.coeff 5
    let k := L.coeff 4-W.coeff 2*f
    M.coeff 6=L.coeff 2+a*L.coeff 4+b*g-V.coeff 4*f-V.coeff 5*g-V.coeff 6*k ∧
    M.coeff 5=L.coeff 1+a*L.coeff 3+b*L.coeff 4-V.coeff 3*f-V.coeff 4*g-V.coeff 5*k ∧
    M.coeff 3=a*L.coeff 1+b*L.coeff 2-V.coeff 1*f-V.coeff 2*g-V.coeff 3*k ∧
    N.coeff 3=(V.coeff 4-W.coeff 0-W.coeff 2*a)*V.coeff 3+
        b*(f-(V.coeff 2-W.coeff 0*a-W.coeff 1*b))+a*(g-(V.coeff 1-W.coeff 0*b))
  dsimp only
  rw [he,hr]
  refine ⟨?_,?_,?_,?_⟩
  · rw [coeff_sub,coeff_add,coeff_C_mul,coeff_eq_zero_above hu.degree.le (by decide : 4<6),
      coeff_window hu.degree.le hL 6 (by decide),coeff_window hv.degree.le hk 6 (by decide)]
    norm_num [divWindow,u0,u1,u2,u3,hu.top,hK,h1,h2]
    ring
  · rw [coeff_sub,coeff_add,coeff_C_mul,coeff_eq_zero_above hu.degree.le (by decide : 4<5),
      coeff_window hu.degree.le hL 5 (by decide),coeff_window hv.degree.le hk 5 (by decide)]
    norm_num [divWindow,u0,u1,u2,u3,hu.top,hK,h1,h2]
    ring
  · rw [coeff_sub,coeff_add,coeff_C_mul,
      coeff_window hu.degree.le hL 3 (by decide),coeff_window hv.degree.le hk 3 (by decide)]
    norm_num [divWindow,u0,u1,u2,u3,hK,h1,h2]
    ring
  rw [coeff_add,coeff_C_mul,coeff_window hu.degree.le hd 3 (by decide)]
  norm_num [divWindow,u0,u1,u2,u3,coeff_sub,h2,h1,d4,d1,d2]
  ring

#print axioms reciprocal_linear_slots
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


