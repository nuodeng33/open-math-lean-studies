import FirstPeakSixFiniteFirst
import FirstPeakSixEntrance
import FirstPeakSixSlopeRegular
import FirstPeakPoleRows
import FirstPeakSixTestX
import FirstPeakCubic
import FirstPeakRead
import FirstPoleQRead

/-! The first odd direction at a sixth unit for every c. The reciprocal quotient is confined to the packet. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {x : AffineB.Fiber (target K dst₁)} {ρ : K}

theorem whole_scale (h : Passage A.valuation x ρ) (hc : CenteredAtZero A.valuation)
    (a : A.valuation (inputAt x ρ).a<1) (b : A.valuation (inputAt x ρ).b<1)
    (g : A.valuation (inputAt x ρ).g<1) (f : A.valuation (inputAt x ρ).f=1)
    (t : A.valuation (inputAt x ρ).t≤1) :
    ∃ o, Scale A.valuation (targetAt x ρ) (inputAt x ρ) o := by
  let v := A.valuation
  let Y := targetAt x ρ
  let w := inputAt x ρ
  have m := h.model hc
  have p : v (entry Y w)<1 := m.prefix_small hc a b
  have r : v w.r<1 := by
    rcases le_or_gt (v w.c) 1 with hc0|hc0
    · exact m.sixth_r hc a b f g t hc0
    let _ : CharZero (ResidueField A) := residual_charZero hc
    obtain ⟨s,r⟩ := m.low_integral hc t (.inr (.inl f))
    exact (red_vanish r).mp (m.pole_rows hc t s r hc0).2.1
  obtain ⟨o,e⟩ := compare5 v (Y.coeff 29) w.b w.g (entry Y w) w.r
  have y : v (Y.coeff 29)≤v o := by rw [e];exact le_max_left _ _
  have pos : 0<v ρ^3*v (parameter K) :=
    mul_pos (pow_pos (pos_of_ne_zero (v.ne_zero_iff.mpr h.nz)) _)
      (pos_of_ne_zero (v.ne_zero_iff.mpr (parameter_ne K)))
  have k : v (Y.coeff 29)=v ρ^3*v (parameter K) := odd_value h hc 29 (by decide)
  have pn := pos.trans_le (k.symm.trans_le y)
  refine ⟨o,v.ne_zero_iff.mp pn.ne',?_,e,?_⟩
  · rw [e]
    exact max_lt (m.small ⟨29,by decide⟩) (max_lt b (max_lt g (max_lt p r)))
  intro j hj hne
  have e' := odd_value h hc j hj
  change v _=v ρ^(32-j.val)*v (parameter K) at e'
  rw [e',show 32-j.val=(29-j.val)+3 by omega,pow_add,mul_assoc]
  have sm := pow_lt_one₀ zero_le h.small (show 29-j.val≠0 by omega)
  exact (mul_lt_of_lt_one_left pos sm).trans_le (k.symm.trans_le y)


theorem no_double {o : K} (h : Model A.valuation Y w) (m : Scale A.valuation Y w o)
    (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hf : A.valuation w.f=1)
    (ht : A.valuation w.t≤1) (hc0 : 1<A.valuation w.c)
    (hx : 1<A.valuation w.x) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨hs,hr⟩ := h.low_integral hc ht (.inr (.inl hf))
  have s : red A w.s=0 := (h.pole_rows hc ht hs hr hc0).1
  have e : A.valuation w.x⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hx)).mpr hx
  have xn := A.valuation.ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  have lim := mix_lift m h hc ha hf ht hs hc0 true w.x⁻¹ e.le (inv_mul_cancel₀ xn)
  rw [(red_vanish e.le).mpr e] at lim
  have un : red A w.f≠0 := fun z => ((red_vanish h.f).mp z).ne hf
  exact Polar.derivative lim rfl rfl s un (active m)

theorem beyond_data {o : K} (h : Model A.valuation Y w) (m : Scale A.valuation Y w o)
    (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hf : A.valuation w.f=1)
    (ht : A.valuation w.t≤1) (hc0 : 1<A.valuation w.c)
    (hx : A.valuation w.x≤1) : RegularData A Y w := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨hs,hr⟩ := h.low_integral hc ht (.inr (.inl hf))
  have s : red A w.s=0 := (h.pole_rows hc ht hs hr hc0).1
  have lim := mix_lift m h hc ha hf ht hs hc0 false w.x hx rfl
  have un : red A w.f≠0 := fun z => ((red_vanish h.f).mp z).ne hf
  obtain ⟨yn,b,g,p,r,d,t⟩ := Regular.derivative lim rfl rfl s un (active m)
  obtain ⟨by29,bb,bg,bp,br⟩ := sizes m
  let y := Y.coeff 29
  have unit : A.valuation (y/o)=1 := unit_read (reads.of_le by29) yn
  have ov := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz)
  have yu : A.valuation y=A.valuation o := by
    rw [map_div₀,div_eq_one_iff_eq ov.ne'] at unit
    exact unit
  have nz := A.valuation.ne_zero_iff.mp (yu.trans_ne ov.ne')
  have small (k : K) (q : A.valuation (k/o)≤1) (z : red A (k/o)=0) :
      A.valuation k<A.valuation y := by
    have u := (red_vanish q).mp z
    rw [map_div₀,div_lt_one₀ ov] at u
    exact u.trans_eq yu.symm
  refine ⟨⟨nz,yu.trans_lt m.small,yu.trans m.largest,
      fun j a e => (m.lower j a e).trans_eq yu.symm⟩,(red_vanish h.d).mp d,
    (red_vanish hs).mp s,(red_vanish ht).mp t,small _ bg g,small _ bp p,small _ br r,?_⟩
  have n : reads A (5:K) 5 := by
    have e := read_scalar (5:A)
    change reads A (A.subtype 5) (residue A 5) at e
    rw [map_ofNat,map_ofNat] at e
    exact e
  have z := (n.mul (reads.of_le bb)).sub (reads.of_le by29).twice
  change 5*red A (w.b/o)=2*red A (Y.coeff 29/o) at b
  rw [b,sub_self] at z
  have l := (red_vanish z.1).mp z.2
  have u : A.valuation (5:K)=1 := by simpa using hc.integer_unit 5 (by decide)
  change A.valuation (w.b/y-2/5)<1
  rw [show w.b/y-2/5=(5*(w.b/o)-2*(y/o))/(5*(y/o)) by
      rw [sub_div,mul_div_mul_left _ _ (by norm_num : (5:K)≠0),div_div_div_cancel_right₀ m.nz,
        mul_div_mul_right _ _ (div_ne_zero nz m.nz)],map_div₀,map_mul A.valuation 5 (y/o),u,unit,one_mul,div_one]
  exact l


theorem sixth_finite_t [IsAlgClosed K] (h : Passage A.valuation x ρ)
    (hc : CenteredAtZero A.valuation)
    (a : A.valuation (inputAt x ρ).a<1) (b : A.valuation (inputAt x ρ).b<1)
    (g : A.valuation (inputAt x ρ).g<1) (f : A.valuation (inputAt x ρ).f=1)
    (t : A.valuation (inputAt x ρ).t≤1) :
    packet A.valuation x ∨
      (A.valuation (inputAt x ρ).x≤1 ∧ RegularData A (targetAt x ρ) (inputAt x ρ)) := by
  obtain ⟨o,m⟩ := whole_scale h hc a b g f t
  rcases le_or_gt (A.valuation (inputAt x ρ).x) 1 with q|q
  · refine .inr ⟨q,?_⟩
    rcases le_or_gt (A.valuation (inputAt x ρ).c) 1 with c|c
    · exact regular_data (h.model hc) m hc a f t c q
    exact beyond_data (h.model hc) m hc a f t c q
  rcases le_or_gt (A.valuation (inputAt x ρ).c) 1 with c|c
  · exact .inl (h.packet_of_polar_sixth hc a b g f t c q)
  exact (no_double (h.model hc) m hc a f t c q).elim

#print axioms whole_scale
#print axioms no_double
#print axioms beyond_data
#print axioms sixth_finite_t
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! For a non-packet regular direction the original quotient tends to zero, including the chart at infinity. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}

theorem small_x (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hf : A.valuation w.f=1)
    (hx : A.valuation w.x≤1) (r : RegularData A Y w) : A.valuation w.x<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨m,d,s,t,g,p,l,b⟩ := r
  let y := Y.coeff 29
  let z := vertex A w y
  obtain ⟨_,bb,bg,bp,br⟩ := sizes m
  have yv := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr m.nz)
  have small (k : K) (q : A.valuation (k/y)≤1) (e : A.valuation k<A.valuation y) :
      red A (k/y)=0 := by
    rw [red_vanish q,map_div₀,div_lt_one₀ yv]
    exact e
  have bq : reads A (2/5:K) (2/5) := by
    let q := algebraMap ℚ A (2/5)
    have v := read_scalar q
    change reads A (rat A.subtype q) (rat (residue A) q) at v
    unfold q at v
    rw [AlgHom.commutes,AlgHom.commutes] at v
    norm_num at v
    exact v
  have u : red A (y/y)=1 := by rw [div_self m.nz,red_one]
  have hbr : z.b=2/5*red A (y/y) := by
    rw [u,mul_one]
    have v := (reads.of_le bb).sub bq
    exact sub_eq_zero.mp (v.2.symm.trans ((red_vanish v.1).mpr b))
  by_contra! q
  have unit := hx.antisymm q
  have nz := A.valuation.ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  have inv : A.valuation w.x⁻¹≤1 := by rw [map_inv₀,unit,inv_one]
  have un : z.f≠0 := fun e => ((red_vanish h.f).mp e).ne hf
  apply unit_excluded (w:=z) (a:=red A w.x⁻¹) (u.trans_ne one_ne_zero) rfl hbr un
    (small _ bg g) ((red_vanish h.d).mpr d) ((red_vanish t.le).mpr t)
    ((red_vanish s.le).mpr s) (small _ br l)
  have pp : red A (entry Y w/y)=0 := small _ bp p
  rcases le_or_gt (A.valuation w.c) 1 with c|c
  · left
    have e := lift_limit m h hc ha hf t.le s.le c true _ inv (inv_mul_cancel₀ nz)
    change limit true _ z _ (red A (entry Y w/y)) at e
    rw [pp] at e
    exact e
  right
  have e := mix_lift m h hc ha hf t.le s.le c true _ inv (inv_mul_cancel₀ nz)
  change mixLimit true _ (chosen z 0) _ (red A (entry Y w/y)) at e
  rw [pp] at e
  exact e

#print axioms small_x
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Both original quotient coefficients vanish on the regular direction. Only F, the sixth pivot, is used to read back the constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}

theorem small_P6 (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hb : A.valuation w.b<1) (hd : A.valuation w.d<1)
    (hg : A.valuation w.g<1) :
    A.valuation ((pOf Y (sectionT Y w)).coeff 6)<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let z := shadow A w 0 0 0 0
  have a : z.a=0 := (red_vanish h.a).mpr ha
  have b : z.b=0 := (red_vanish h.b).mpr hb
  have d : z.d=0 := (red_vanish h.d).mpr hd
  have g : z.g=0 := (red_vanish h.g).mpr hg
  have v := (Small.leaders z a b rfl rfl).2.2.2.2.2
  rw [d,g] at v
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,add_zero] at v
  have r := (h.read_columns hc).2.2.2 6
  have p0 : red A (entry Y w)=0 := (red_vanish (h.p11 hc)).mpr (h.prefix_small hc ha hb)
  rw [p0] at r
  apply (red_vanish r.1).mp
  have e := r.2
  rw [trial,prefix_zero _ _ rfl] at e
  exact e.trans v

theorem small_u (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hb : A.valuation w.b<1) (hd : A.valuation w.d<1)
    (hf : A.valuation w.f=1) (hg : A.valuation w.g<1)
    (hs : A.valuation w.s≤1) (hx : A.valuation w.x<1) :
    A.valuation w.u<1 := by
  let v := A.valuation
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let Q := Y/ₘT
  let P := pOf Y T
  let g := parityGrade v 1
  have lift {D : K[X]} (b : ∀ i, v (D.coeff i)≤1) : g.Good D :=
    fun i => ⟨b i,fun _ => b i⟩
  obtain ⟨t,d,a,_,p,_⟩ := h.all_integral hc
  obtain ⟨_,c1,c2,c3,_⟩ := graded_four g h.center (section_center Y w)
    h.gradeY (lift t) (lift d) (lift a)
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
  have y : v (Y.coeff 30)<1 := h.small ⟨30,by decide⟩
  have v6 : v (V.coeff 6)<1 := by
    have e : V.coeff 6=Y.coeff 30-2*w.a := (actual_second_H_constant h.center w).1
    rw [e,two_mul]
    exact v.map_sub_lt y (v.map_add_lt ha ha)
  have r0 : v ((shiftR0 Q V).coeff 6)<1 := by
    have e : (shiftR0 Q V).coeff 6=P.coeff 6-
        (P.coeff 11*V.coeff 3+(P.coeff 8-P.coeff 11*V.coeff 5)*V.coeff 6) :=
      slot_R0 h.center ok.cent ok.P10 p9 6 (by decide)
    rw [e,mul_comm _ (V.coeff 6)]
    exact v.map_sub_lt (small_P6 h hc ha hb hd hg) (v.map_add_lt
      (Six.small_times v (h.prefix_small hc ha hb) (d 3))
      (Six.small_times v v6 (v.map_sub_le (p 8) (Six.times_bounded v (p 11) (d 5)))))
  have eq : 0=(shiftR0 Q V).coeff 6+w.x*(shiftR1 Q V U).coeff 6+
      w.x^2*(shiftR2 Q V U).coeff 6+w.x^3*(shiftR3 Q V U).coeff 6+w.f*w.u-w.x*w.s := by
    have e := cubic_row h.center w h.solve 6 (by decide)
    dsimp only at e
    rw [ite_eq_right (by decide),sub_zero,ok.L6,shiftLin,ite_eq_left rfl] at e
    exact e
  have h2 : v (w.x^2)<1 := by rw [map_pow];exact pow_lt_one₀ zero_le hx (by decide)
  have h3 : v (w.x^3)<1 := by rw [map_pow];exact pow_lt_one₀ zero_le hx (by decide)
  have u : v (w.f*w.u)<1 := by
    rw [show w.f*w.u=w.x*w.s-((shiftR0 Q V).coeff 6+w.x*(shiftR1 Q V U).coeff 6+
      w.x^2*(shiftR2 Q V U).coeff 6+w.x^3*(shiftR3 Q V U).coeff 6) by linear_combination -eq]
    exact v.map_sub_lt (Six.small_times v hx hs) (v.map_add_lt (v.map_add_lt
      (v.map_add_lt r0 (Six.small_times v hx (c1 6).1)) (Six.small_times v h2 (c2 6).1))
      (Six.small_times v h3 (c3 6).1))
  rw [map_mul,show v w.f=1 from hf,one_mul] at u
  exact u

#print axioms small_P6
#print axioms small_u
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Actual sixth unit at a first pole. Either the quotient pole enters the original packet, or both quotient coefficients vanish on the physical scale and Y₂₉ controls every odd quantity. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail Direction
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {x : AffineB.Fiber (target K dst₁)} {ρ : K}

theorem Passage.sixth_origin (hc : CenteredAtZero A.valuation)
    (h : Passage A.valuation x ρ)
    (ha : A.valuation ((highCoeffs x.val).atScale ρ).a<1)
    (hb : A.valuation ((highCoeffs x.val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows x.val).G)<1)
    (hf : A.valuation (ρ^6*(originalRows x.val).F)=1)
    (ht : A.valuation (ρ^8*(originalRows x.val).t)≤1) :
    packet A.valuation x ∨
    let w := inputAt x ρ
    let y := ρ^3*target K dst₁ 29
    A.valuation w.x<1 ∧ A.valuation w.u<1 ∧
      A.valuation w.d<1 ∧ A.valuation w.s<1 ∧ A.valuation w.t<1 ∧
      A.valuation w.g<A.valuation y ∧ A.valuation (entry (targetAt x ρ) w)<A.valuation y ∧
      A.valuation w.r<A.valuation y ∧ A.valuation (w.b/y-2/5)<1 := by
  rcases sixth_finite_t h hc ha hb hg hf ht with p|⟨e,r⟩
  · exact .inl p
  right
  have q := small_x (h.model hc) hc ha hf e r
  have u := small_u (h.model hc) hc ha hb r.2.1 hf hg r.2.2.1.le q
  dsimp only
  rw [←show (targetAt x ρ).coeff 29=ρ^3*target K dst₁ 29 from h.coefficient 29]
  exact ⟨q,u,r.2⟩

#print axioms Passage.sixth_origin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
