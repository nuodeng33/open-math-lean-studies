import FirstPeakFifthRelative

/-! In the small quotient regime the surviving unit is determined algebraically. The only excluded equality of scales follows from the original signed field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {u m f s r z x d q k l p h j n o k0 t0 t3 t4 t5 t6 t7 : K}
    {a₁ b₁ u₁ v₁ p₁ t₁ w₁ y₁ z₁ : K}

omit [CharZero K] in
theorem weak_cubic
    (U : reads A a₁ (1/3))
    (un : u≠0) (mn : m≠0) (su : A.valuation u<1)
    (K₁ : A.valuation (k/u^6/m)≤1)
    (L₁ : A.valuation (l/m)≤1) (F₁ : A.valuation (f/u^6)≤1)
    (Q : Quotient o s r f k l h (j-p) a₁ b₁ u₁ v₁ p₁ t₁ w₁ y₁ z₁)
    (m0 : A.valuation (o*m)<1)
    (diff : A.valuation ((s-f*r)/m)≤1) (t : A.valuation (u₁/u^6)≤1)
    (b : A.valuation (p₁/u^6)≤1) :
    A.valuation (o*u^3)≥1 ∧ (1<A.valuation (o*u^3) → red A (p₁/u^6)=0) := by
  let v := A.valuation
  let c := o*u^3
  let w := o*m
  have six : 0=a₁+w*(-((s-f*r)/m))+
      c*u^3*(u₁/u^6)+c^2*(p₁/u^6)+c^2*w*(k/u^6/m-l/m*(f/u^6)) := by
    have id : w*(-((s-f*r)/m))+c*u^3*(u₁/u^6)+c^2*(p₁/u^6)+
        c^2*w*(k/u^6/m-l/m*(f/u^6))=
        o*(u₁-(s-f*r))+o^2*p₁+o^3*(k-l*f) := by
      unfold w c
      field_simp <;> ring
    linear_combination Q.six-id
  have s0 : v (a₁)=1 := unit_read U (by norm_num)
  have h0 : v (k/u^6/m-l/m*(f/u^6))≤1 := v.map_sub_le K₁ (Six.times_bounded _ L₁ F₁)
  have e : v (-((s-f*r)/m))≤1 := by rw [Valuation.map_neg];exact diff
  have j0 : v (u^3*(u₁/u^6))<1 :=
    Six.small_times _ (by rw [map_pow];exact pow_lt_one₀ zero_le su (by decide)) t
  have small := Six.small_times _ m0 e
  constructor
  · by_contra! low
    have c2 : v (c^2)<1 := by rw [map_pow];exact pow_lt_one₀ zero_le low (by decide)
    have bx : v (c*u^3*(u₁/u^6))<1 := by
      rw [mul_assoc]
      exact Six.small_times _ low j0.le
    have by' : v (c^2*w*(k/u^6/m-l/m*(f/u^6)))<1 :=
      Six.small_times _ (Six.small_times _ c2 m0.le) h0
    have k0 := v.map_add_lt (v.map_add_lt (v.map_add_lt small bx)
      (Six.small_times _ c2 b)) by'
    have eq : w*(-((s-f*r)/m))+c*u^3*(u₁/u^6)+c^2*(p₁/u^6)+
        c^2*w*(k/u^6/m-l/m*(f/u^6))= -a₁ := by linear_combination -six
    rw [eq,Valuation.map_neg,s0] at k0
    exact lt_irrefl _ k0
  intro large
  have cn := v.ne_zero_iff.mp (zero_lt_one.trans large).ne'
  have iv : v c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ large
  have sq : v (c⁻¹^2)<1 := by rw [map_pow];exact pow_lt_one₀ zero_le iv (by decide)
  have a := v.map_add_lt (v.map_add_lt (Six.small_times _ sq (v.map_add_le s0.le small.le))
    (Six.small_times _ iv j0.le)) (Six.small_times _ m0 h0)
  have eq : c⁻¹^2*(a₁+w*(-((s-f*r)/m)))+c⁻¹*(u^3*(u₁/u^6))+
      w*(k/u^6/m-l/m*(f/u^6))= -(p₁/u^6) := by
    change c≠0 at cn
    apply mul_left_cancel₀ (pow_ne_zero 2 cn)
    have id : c^2*(c⁻¹^2*(a₁+w*(-((s-f*r)/m)))+c⁻¹*(u^3*(u₁/u^6))+
        w*(k/u^6/m-l/m*(f/u^6)))=
        a₁+w*(-((s-f*r)/m))+c*u^3*(u₁/u^6)+c^2*w*(k/u^6/m-l/m*(f/u^6)) := by
      field_simp <;> ring
    rw [id]
    linear_combination -six
  rw [eq,Valuation.map_neg] at a
  exact (reads.of_lt a).2

omit [CharZero K] in
theorem weak_false
    (H : Inputs A u m f r z x d q k l p h k0)
    (E : Exact f s r z x d q k l p h j n o k0 t0 t3 t4 t5 t6 t7)
    (Q : Quotient o s r f k l h (j-p) a₁ b₁ u₁ v₁ p₁ t₁ w₁ y₁ z₁)
    (R : ResidueField A)
    (J : reads A (j/u^6/m) (Short A j u m))
    (N : reads A (n/u^6) (-2*Ratio A f (u^6)/3))
    (U : reads A a₁ (1/3))
    (t : A.valuation (u₁/u^6)≤1)
    (B : reads A (p₁/u^6) (-(5*Ratio A l (u^3)^2/16+R)))
    (sm : A.valuation (o*m)<1)
    (rel : Ratio A q m≠0 → A.valuation ((s-f*r)/m)≤1)
    (phase : Ratio A f (u^6)=0 → Ratio A m (u^3)^2=0 → A.valuation (o*u^3)≠1)
    (top : Ratio A f (u^6)≠0 ∨ R≠0 ∨ Ratio A m (u^3)^2≠0)
    (i : Initial (Ratio A d m) (Ratio A q m) (Ratio A m (u^3)^2) R (Ratio A f (u^6))
      (2*Ratio A q m*Ratio A d m) (Ratio A l m) (Short A x u m) (Ratio A (s/r) (u^6))
      (Short A k u m) (Short A p u m) (Short A j u m) (-2*Ratio A f (u^6)/3) (Label A h u m)) :
    False := by
  have a := reads.of_lt sm
  have mn := H.mn
  have p0 : Short A p u m=0 := by
    have e := a.mul (reads.of_le H.vh)
    rw [zero_mul,show o*m*(h/u^6/m^2)=p/u^6/m by rw [E.hp];field_simp] at e
    exact e.2
  have n0 : -2*Ratio A f (u^6)/3=0 := by
    have e := a.mul J
    rw [zero_mul,show o*m*(j/u^6/m)=n/u^6 by rw [E.hn];field_simp] at e
    exact N.2.symm.trans e.2
  obtain ⟨f0,q0⟩ := i.weak p0 n0 top
  obtain ⟨ge,hi⟩ := weak_cubic U H.un mn H.su H.vk H.vl H.vf Q sm (rel q0) t B.1
  have small : A.valuation (m/u^3)<1 := by
    rw [show m/u^3=o*m/(o*u^3) by
      have on' : o≠0 := left_ne_zero_of_mul (A.valuation.ne_zero_iff.mp
        (zero_lt_one.trans_le ge).ne')
      field_simp,map_div₀,div_lt_one₀ (zero_lt_one.trans_le ge)]
    exact sm.trans_le ge
  have v : Ratio A m (u^3)=0 := (reads.of_lt small).2
  have t0 : Ratio A m (u^3)^2=0 := by rw [v];norm_num
  have zero : Ratio A l (u^3)=0 := by
    change red A (l/u^3)=0
    rw [(H.rescale (reads.of_le H.vl)).2,v,mul_zero]
  have high := hi (ge.lt_of_ne (phase f0 t0).symm)
  rw [B.2,zero] at high
  have r0 : R=0 := by linear_combination -high
  exact top.elim (fun u => u f0) (fun e => e.elim (fun u => u r0) (fun u => u t0))

#print axioms weak_cubic
#print axioms weak_false
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! At a dominant reciprocal quotient, cancellation is done over the source field. Both extra equations remain valid even when the normalized relative constant vanishes. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
variable {K : Type} [Field K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {u m f s r z x d q k l p h j n o k0 t0 t3 t4 t5 t6 t7 : K}
    {a₁ b₁ u₁ v₁ p₁ t₁ w₁ y₁ z₁ : K}

theorem strong
    (H : Inputs A u m f r z x d q k l p h k0)
    (E : Exact f s r z x d q k l p h j n o k0 t0 t3 t4 t5 t6 t7)
    (Q : Quotient o s r f k l h (j-p) a₁ b₁ u₁ v₁ p₁ t₁ w₁ y₁ z₁)
    (R : ResidueField A)
    (J : reads A (j/u^6/m) (Short A j u m))
    (N : reads A (n/u^6) (-2*Ratio A f (u^6)/3))
    (U : reads A a₁ (1/3))
    (V : A.valuation (b₁/u^6)≤1)
    (t : A.valuation (u₁/u^6)≤1)
    (B : reads A (p₁/u^6) (-(5*Ratio A l (u^3)^2/16+R)))
    (C : reads A (v₁/u^6) (4*Ratio A f (u^6)/3-(5*Ratio A l (u^3)^2/16+R)))
    (L : reads A (t₁/u^6/m) (5*Short A k u m/3-5*Ratio A l m^3*Ratio A m (u^3)^2/16+
      5*Ratio A l m*Ratio A f (u^6)/3-Ratio A l m*R))
    (W : A.valuation w₁≤1) (Y : A.valuation y₁≤1) (Z : reads A z₁ (5/3))
    (S : A.valuation (s/r/u^6)≤1) (ge : 1≤A.valuation (o*m)) :
    Extra (Ratio A d m) (Ratio A q m) (Ratio A o⁻¹ m) (Ratio A f (u^6)) R (Ratio A m (u^3)^2)
      (2*Ratio A q m*Ratio A d m) (Ratio A l m) (Ratio A (s/r) (u^6))
      (Short A k u m) (Short A p u m) (Short A j u m) (-2*Ratio A f (u^6)/3) (Label A h u m) := by
  let K₀ := Short A k u m
  let L₀ := Ratio A l m
  let P := Short A p u m
  let F := Ratio A f (u^6)
  let V₀ := Label A h u m
  let M := Short A j u m-P
  let e := o⁻¹
  let e₀ := Ratio A e m
  let Q₀ := Ratio A q m
  let R₀ := Ratio A (s/r) (u^6)
  let T := Ratio A m (u^3)^2
  have on' := left_ne_zero_of_mul (A.valuation.ne_zero_iff.mp (zero_lt_one.trans_le ge).ne')
  have rn := right_ne_zero_of_mul (A.valuation.ne_zero_iff.mp
    ((unit_read H.nine one_ne_zero).trans_ne one_ne_zero))
  have mn := H.mn
  have un := H.un
  have er : reads A (e/m) e₀ := reads.of_le (by
    rw [show e/m=(o*m)⁻¹ by rw [mul_inv,div_eq_mul_inv];rfl,map_inv₀]
    exact inv_le_one_of_one_le₀ ge)
  have a : reads A (k/u^6/m) K₀ := reads.of_le H.vk
  have b : reads A (l/m) L₀ := reads.of_le H.vl
  have c : reads A (p/u^6/m) P := reads.of_le H.vp
  have w : reads A (f/u^6) F := reads.of_le H.vf
  have y : reads A (h/u^6/m^2) V₀ := reads.of_le H.vh
  have z : reads A ((j-p)/u^6/m) M := by convert J.sub c using 1;ring
  have l' : Ratio A l (u^3)=L₀*Ratio A m (u^3) := (H.rescale b).2
  rw [l'] at B C
  have q0 : reads A (q/m) Q₀ := reads.of_le H.vq
  have s0 : reads A (s/r/u^6) R₀ := reads.of_le S
  have ms := reads.of_lt H.msmall
  have e2 := read_pow er 2
  have e3 := read_pow er 3
  have t0' := read_pow (reads.of_le H.sm) 2
  have diff := e2.mul H.nine
  constructor
  · have r := er.mul c
    have id : e/m*(p/u^6/m)=h/u^6/m^2 := by rw [E.hp];unfold e;field_simp
    rw [id] at r
    exact y.2.symm.trans r.2
  · have r := er.mul N
    have id : e/m*(n/u^6)=j/u^6/m := by rw [E.hn];unfold e;field_simp
    rw [id] at r
    exact J.2.symm.trans r.2
  · have low := (((a.sub (b.mul w)).add (er.mul B)).add
      (e2.mul (ms.mul (reads.of_le t)))).add (e3.mul (t0'.mul U))
    have r0 := ((q0.twice.mul low).add (diff.mul (w.sub s0))).2.symm
    have eq : 2*(q/m)*(k/u^6/m-l/m*(f/u^6)+e/m*(p₁/u^6)+
        (e/m)^2*(m*(u₁/u^6))+(e/m)^3*((m/u^3)^2*a₁))+
        (e/m)^2*(2*q*r)*(f/u^6-s/r/u^6)=0 := by
      have id : 2*(q/m)*(k/u^6/m-l/m*(f/u^6)+e/m*(p₁/u^6)+
          (e/m)^2*(m*(u₁/u^6))+(e/m)^3*((m/u^3)^2*a₁))+
          (e/m)^2*(2*q*r)*(f/u^6-s/r/u^6)=
          2*q*(a₁+o*(u₁-(s-f*r))+o^2*p₁+o^3*(k-l*f))/u^6/m^2/o^3 := by
        unfold e
        field_simp <;> ring
      rw [id,←Q.six,mul_zero,zero_div,zero_div,zero_div]
    rw [eq,red_zero] at r0
    change 2*Q₀*(K₀-L₀*F-e₀*(5*L₀^2*T/16+R)+e₀^3*T/3)+e₀^2*(F-R₀)=0
    unfold T
    change 2*Q₀*(K₀-L₀*F+e₀*(-(5*(L₀*Ratio A m (u^3))^2/16+R))+
      e₀^2*(0*red A (u₁/u^6))+e₀^3*(Ratio A m (u^3)^2*(1/3)))+e₀^2*1*(F-R₀)=0 at r0
    linear_combination r0
  have low := (((((a.twice.mul b).sub y).sub (z.mul b)).add (er.mul (L.sub (z.mul Z)))).add
      (e2.mul (C.sub ((ms.mul z).mul (reads.of_le Y))))).add
      (e3.mul (ms.mul ((reads.of_le V).sub ((ms.mul z).mul (reads.of_le W)))))
  have r0 := ((q0.twice.mul low).add (diff.mul ((z.sub a).sub (b.mul s0)))).2.symm
  have eq : 2*(q/m)*(2*(k/u^6/m)*(l/m)-h/u^6/m^2-(j-p)/u^6/m*(l/m)+
      e/m*(t₁/u^6/m-(j-p)/u^6/m*z₁)+(e/m)^2*(v₁/u^6-m*((j-p)/u^6/m)*y₁)+
      (e/m)^3*(m*(b₁/u^6-m*((j-p)/u^6/m)*w₁)))+
      (e/m)^2*(2*q*r)*((j-p)/u^6/m-k/u^6/m-l/m*(s/r/u^6))=0 := by
    have id : 2*(q/m)*(2*(k/u^6/m)*(l/m)-h/u^6/m^2-(j-p)/u^6/m*(l/m)+
        e/m*(t₁/u^6/m-(j-p)/u^6/m*z₁)+(e/m)^2*(v₁/u^6-m*((j-p)/u^6/m)*y₁)+
        (e/m)^3*(m*(b₁/u^6-m*((j-p)/u^6/m)*w₁)))+
        (e/m)^2*(2*q*r)*((j-p)/u^6/m-k/u^6/m-l/m*(s/r/u^6))=
        2*q*(b₁-(j-p)*w₁+o*(v₁-(j-p)*y₁-s*l-r*(k-(j-p)))+
          o^2*(t₁-(j-p)*z₁)+o^3*(2*k*l-h-(j-p)*l))/u^6/m^3/o^3 := by
      unfold e
      field_simp <;> ring
    rw [id,←Q.three,mul_zero,zero_div,zero_div,zero_div]
  rw [eq,red_zero] at r0
  dsimp only [Q₀,K₀,L₀,P,F,V₀,M,e₀,e,R₀] at r0
  linear_combination r0

#print axioms strong
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
