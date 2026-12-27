import SecondPoleLinkShiftDominance

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1600000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The constant displacement is bounded by the square of the
quartic scale, even when the quadratic coordinate is much larger. -/
theorem disp_c_bound (t c s f O L E W : K) (T : Γ)
    (ht : v t≤T) (hT : 1≤T) (hs : T^2<v s) (hsf : v s*v f=T^2)
    (hf : v f≤1) (h2 : v 2=1) (ho : v O≤v f) (hl : v L≤v f) (he : v E≤1) (hw : v W≤v f)
    (h : 2*c*s-t^2*f+O+t*L-s*E-s^2*W=0) : v c≤T^2 := by
  have hT₂ : T≤T^2 := by rw [pow_two];exact le_mul_of_one_le_right zero_le hT
  have hp := zero_lt_one.trans_le (hT.trans hT₂)
  have hsp := hp.trans hs
  have hsu := le_mul_of_one_le_left (show 0≤v s from zero_le) (hT.trans hT₂)
  have h' : v (2*c*s)≤T^2*v s := by
    rw [show 2*c*s=t^2*f-O-t*L+s*E+s^2*W by linear_combination h]
    have small {a b : K} (ha : v a≤v s) (hb : v b≤1) : v (a*b)≤T^2*v s := by
      rw [map_mul];exact (mul_le_of_le_one_right zero_le hb).trans (ha.trans hsu)
    apply v.map_add_le (v.map_add_le (v.map_sub_le
      (v.map_sub_le (small (by rw [map_pow];exact (pow_le_pow_left₀ zero_le ht 2).trans hs.le) hf)
        (ho.trans (hf.trans ((hT.trans hT₂).trans (hs.le.trans hsu)))))
      (small (ht.trans (hT₂.trans hs.le)) (hl.trans hf))) (small le_rfl he))
    rw [map_mul,map_pow,pow_two,mul_assoc,mul_comm (T^2)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw zero_le).trans hsf.le) zero_le
  rw [map_mul,map_mul,h2,one_mul] at h'
  exact (mul_le_mul_iff_left₀ hsp).mp h'

theorem disp_r_bound (t c s r O J e W : K) (T F : Γ)
    (ht : v t≤T) (hT : 1≤T) (hc : v c≤v s) (h2 : v 2=1)
    (ho : v O≤F) (hj : v J≤F) (he : v s*v e≤F) (hw : v W≤1)
    (h : 0=O-t*J+s*e*W-c*e+2*s*r) : v s*v r≤T*F := by
  have hT' := le_mul_of_one_le_left (show 0≤F from zero_le) hT
  have h' : v (2*s*r)≤T*F := by
    rw [show 2*s*r=c*e-(O-t*J+s*e*W) by linear_combination -h]
    apply v.map_sub_le
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hc zero_le).trans (he.trans hT')
    apply v.map_add_le (v.map_sub_le (ho.trans hT') (by
      rw [map_mul];exact mul_le_mul ht hj zero_le zero_le))
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hw).trans (he.trans hT')
  rwa [map_mul,map_mul,h2,one_mul] at h'

theorem disp_b_bound (t c s r g O L D W P S H : K) (T F : Γ)
    (ht : v t≤T) (hT : 1≤T) (hc : v c≤T^2) (h2 : v 2=1)
    (hsf : v s*F=T^2) (hsr : v s*v r≤T*F)
    (hf : F≤1) (hr : v r≤1) (hg : v g≤1) (ho : v O≤1) (hl : v L≤1)
    (hd : v D≤F) (hh : v H≤1) (hp : v P≤1) (hv : v S≤1)
    (h : 2*c*r-t^2*g=c*H-O-t*L+s*D+s^2*W+r*(P-2*S*s)) :
    v s^2*v W≤T^2 := by
  have hT₂ : T≤T^2 := by rw [pow_two];exact le_mul_of_one_le_right zero_le hT
  have small {x y : K} (hx : v x≤T^2) (hy : v y≤1) : v (x*y)≤T^2 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hy).trans hx
  have hsD : v (s*D)≤T^2 := by
    rw [map_mul];exact (mul_le_mul_of_nonneg_left hd zero_le).trans hsf.le
  have hsR : v (2*S*(s*r))≤T^2 := by
    rw [mul_comm]
    refine small ?_ (by rwa [map_mul,h2,one_mul])
    rw [map_mul]
    exact hsr.trans ((mul_le_of_le_one_right zero_le hf).trans hT₂)
  rw [←map_pow,←map_mul,show s^2*W=2*c*r-t^2*g-c*H+O+t*L-s*D-r*P+2*S*(s*r)
      by linear_combination -h]
  exact v.map_add_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_add_le
    (v.map_sub_le (v.map_sub_le (small (by rwa [map_mul,h2,one_mul]) hr)
      (small (by rw [map_pow];exact pow_le_pow_left₀ zero_le ht _) hg)) (small hc hh))
    (ho.trans (hT.trans hT₂))) (small (ht.trans hT₂) hl)) hsD)
    (small (hr.trans (hT.trans hT₂)) hp)) hsR

theorem disp_g_bound (t c s r g O L D N Cc U V Xs Xr Z : K) (T F : Γ)
    (ht : v t≤T) (hT : 1≤T) (hc : v c≤T^2) (h2 : v 2=1) (h3 : v 3=1)
    (hsf : v s*F=T^2) (hsr : v s*v r≤T*F) (hf : F≤1) (hr : v r≤1) (hg : v g≤1)
    (ho : v O≤1) (hl : v L≤1) (hd : v D≤1) (hn : v N≤1)
    (he : v Cc≤1) (hu : v U≤F) (hv : v V≤1) (hx : v Xs≤F) (hy : v Xr≤1)
    (hz : v Z≤1)
    (h : 0=O+t*L+t^2*D+t^3*N+c*Cc-2*c*t*g+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z-s^2*g-3*t^2*r) :
    v s^2*v g≤T^3 := by
  have hT₂ : T≤T^2 := by rw [pow_two];exact le_mul_of_one_le_right zero_le hT
  have hT₃ : T^2≤T^3 := by rw [pow_succ T 2];exact le_mul_of_one_le_right zero_le hT
  have hh := hT₂.trans hT₃
  have small {x y : K} (hs : v x≤T^3) (hy : v y≤1) : v (x*y)≤T^3 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hy).trans hs
  have hct : v (2*c*t)≤T^3 := by
    rw [map_mul,map_mul,h2,one_mul,pow_succ T 2]
    exact mul_le_mul hc ht zero_le zero_le
  have ha : v (s*(U+t*Xs))≤T^3 := by
    rw [mul_add]
    apply v.map_add_le
    · rw [map_mul];exact (mul_le_mul_of_nonneg_left hu zero_le).trans (hsf.trans_le hT₃)
    rw [mul_left_comm,map_mul,map_mul,pow_succ' T 2]
    exact mul_le_mul ht ((mul_le_mul_of_nonneg_left hx zero_le).trans hsf.le) zero_le zero_le
  have hb : v (r*(V+t*Xr))≤T^3 := by
    rw [mul_comm]
    exact small (v.map_add_le (hv.trans (hT.trans hh)) (small (ht.trans hh) hy)) hr
  have hsr' : v (s*r)≤T^3 := by
    rw [map_mul];exact hsr.trans ((mul_le_of_le_one_right zero_le hf).trans hh)
  have ht₂ : v (t^2)≤T^3 := by rw [map_pow];exact (pow_le_pow_left₀ zero_le ht _).trans hT₃
  rw [←map_pow,←map_mul,show s^2*g=O+t*L+t^2*D+t^3*N+c*Cc-2*c*t*g+
      s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z-3*t^2*r by linear_combination h]
  have hinit := v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
    (ho.trans (hT.trans hh)) (small (ht.trans hh) hl)) (small ht₂ hd))
    (small (x:=t^3) (by rw [map_pow];exact pow_le_pow_left₀ zero_le ht _) hn))
    (small (hc.trans hT₃) he)
  exact v.map_sub_le (v.map_add_le (v.map_add_le (v.map_add_le
    (v.map_sub_le hinit (small hct hg)) ha) hb) (small hsr' hz))
    (small (by rwa [map_mul,h3,one_mul]) hr)

#print axioms disp_g_bound
#print axioms disp_c_bound
#print axioms disp_r_bound
#print axioms disp_b_bound
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_shift_46 (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let O := Y%ₘT
    let e := P.coeff 11
    let H := V.coeff 6*e
    let K := P.coeff 7-e*T.coeff 8
    let L := V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
          e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)
    v (O.coeff 11).snd≤v A*v B ∧ v (W.coeff 2).fst≤1 ∧
      v (O.coeff 9).snd≤v B ∧ v L.snd≤v B ∧ v K.snd≤v A*v B ∧
      v H.snd≤v B ∧ v (P.coeff 8).fst≤1 ∧ v (V.coeff 6).fst≤1 ∧
      (W.coeff 1).snd=3*(shiftb+ratio29) ∧
      z.x*secondFiniteActualH.snd=3*e.snd ∧
      0=(O.coeff 11).snd-z.t*secondFiniteActualH0.snd+
        z.s*e.snd*(W.coeff 2).fst-z.c*e.snd+2*z.s*u.r ∧
      2*z.c*u.r-z.t^2*u.g=z.c*H.snd-(O.coeff 9).snd-z.t*L.snd+z.s*K.snd+
        z.s^2*(W.coeff 1).snd+u.r*((P.coeff 8).fst-2*(V.coeff 6).fst*z.s) := by
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let O := Y%ₘT
  let e := P.coeff 11
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ht.P9,ht.P11,mul_assoc]
  obtain ⟨h,_,h₆,_⟩ := three_low_slots hy ht.cent ht.L7 ht.P10 h9 w.t w.c w.s w.r
  change (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=O.coeff 11-
    w.t*(P.coeff 7-e*V.coeff 4)+w.s*e*W.coeff 2-w.c*e+2*w.s*w.r at h
  have h11 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=0 :=
    second_actual_low_vanish 11 (Or.inr (Or.inr rfl))
  have h7 : P.coeff 7-e*V.coeff 4=secondFiniteActualH0 := by
    obtain ⟨hh,hv,_,_,h7⟩ := zero_section_shifts hy w
    change hOf Y T=hOf Y Z at hh
    change V=vOf Y Z at hv
    change P.coeff 7=secondFiniteActualH0+w.x*hOf Y Z*(vOf Y Z).coeff 4 at h7
    have he : e=w.x*hOf Y T := ht.P11
    rw [h7,he,hh,hv,add_sub_cancel_right]
  rw [h11,h7] at h
  obtain ⟨hTg,hO,hV,hP,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  have he0 : e.fst=0 := (hP 11).1
  have hW' : v (W.coeff 2).fst≤1 := (hW 2).2.trans hA
  obtain ⟨_,_,_,_,_,hx,ht',_,hc,hs,_⟩ := second_original_colors
  have heH : 3*e=w.x*secondFiniteActualH := by
    have hH : 3*hOf Y T=secondFiniteActualH := (actual_second_H_constant hy w).2.2.2.2
    rw [show e=w.x*hOf Y T from ht.P11,←hH]
    ring
  let g := secondFiniteValGrade v (v A) (v B) hA
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let H := V.coeff 6*e
  let K := P.coeff 7-e*T.coeff 8
  let L := V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)
  have hH : g.pure 1 H := g.period (by decide) (g.mul (hV 6) (hP 11))
  have hK : g.pure 3 K := by
    have hK' : g.pure 7 (e*T.coeff 8) := g.period (by decide) (g.mul (hP 11) (hTg 8))
    unfold K
    rw [sub_eq_add_neg]
    exact g.period (by decide) (g.add (hP 7) (g.neg hK'))
  have hL : g.pure 1 L := by
    have ht₀ : g.pure 6 (W.coeff 0*V.coeff 6) := g.mul (hW 0) (hV 6)
    have ht₁ : g.pure 6 (T.coeff 9*V.coeff 5) := g.period (by decide) (g.mul (hTg 9) (hV 5))
    have ht₂ : g.pure 1 (e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) := by
      simp only [sub_eq_add_neg]
      exact g.period (by decide) (g.mul (hP 11) (g.add (g.add (hTg 6) (g.neg ht₀)) (g.neg ht₁)))
    have hv : g.pure 5 (V.coeff 5*P.coeff 8) := g.period (by decide) (g.mul (hV 5) (hP 8))
    have hw : g.pure 5 (W.coeff 2*P.coeff 7) := g.period (by decide) (g.mul (hW 2) (hP 7))
    unfold L
    refine g.add ?_ ht₂
    simp only [sub_eq_add_neg]
    exact g.period (by decide) (g.add (g.add hv (g.neg (hP 5))) (g.neg hw))
  have hW1 : W.coeff 1=3*w.b-Y.coeff 29 := (actual_second_H_constant hy w).2.2.2.1
  have h29 : (Y.coeff 29).snd=secondOriginalTargetLabels 29 := by
    change (secondOriginalDualTarget.coeff (29:Fin 31).val).snd=_
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬(29:Fin 31).val=32 by decide,ite_false,zero_add]
    rfl
  have ht₁ : (W.coeff 1).snd=3*(shiftb+ratio29) := by
    rw [hW1,shiftb_physical,secondFiniteShiftedB,ratio29,
      show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num]
    change 3*u.b+0*w.b.fst-(Y.coeff 29).snd=
      3*(u.b-3/8*secondOriginalTargetLabels 29+secondOriginalTargetLabels 29/24)
    rw [h29]
    ring
  change w.t.snd=0 at ht'
  change w.s.snd=0 at hs
  change w.c.snd=0 at hc
  have h₆' : 2*w.c.fst*w.r.snd-w.t.fst^2*w.g.snd=w.c.fst*H.snd-
      (O.coeff 9).snd-w.t.fst*L.snd+w.s.fst*K.snd+w.s.fst^2*(W.coeff 1).snd+
      w.r.snd*((P.coeff 8).fst-2*(V.coeff 6).fst*w.s.fst) := by
    have h₉ : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 := second_actual_low_vanish 9 (Or.inl rfl)
    rw [h₉,ht.L5] at h₆
    change 0=O.coeff 9-w.t^2*w.g+w.c*(2*w.r-H)-W.coeff 1*w.s^2+
      2*V.coeff 6*w.s*w.r-w.s*K-w.r*P.coeff 8+w.t*L+w.r*e*T.coeff 9 at h₆
    have hr : w.r.fst=0 := second_original_colors.2.2.2.2.2.2.2.2.2.2
    have h' := congrArg TrivSqZeroExt.snd h₆
    simp only [pow_two,TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,
      show ∀ u v : DualNumber PencilSource, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
      show ∀ u v : DualNumber PencilSource, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
      show (2:DualNumber PencilSource).fst=(2:PencilSource) from rfl,
      show (2:DualNumber PencilSource).snd=0 from rfl,
      hr,hs,hc,ht',he0] at h'
    linear_combination -h'
  refine ⟨(hO 11).2,hW',(hO 9).2,hL.2,hK.2,hH.2,(hP 8).2,
    (hV 6).2.trans hA,ht₁,?_,?_,h₆'⟩
  · have he := congrArg TrivSqZeroExt.snd heH
    change 3*e.snd+0*e.fst=w.x.fst*secondFiniteActualH.snd+w.x.snd*secondFiniteActualH.fst at he
    rw [hx,zero_mul,zero_mul,add_zero,add_zero] at he
    exact he.symm
  have h' := congrArg TrivSqZeroExt.snd h
  change 0=(O.coeff 11).snd-w.t.fst*secondFiniteActualH0.snd+
    w.s.fst*e.snd*(W.coeff 2).fst-w.c.fst*e.snd+2*w.s.fst*w.r.snd
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ u v : DualNumber PencilSource, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber PencilSource, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    show (2:DualNumber PencilSource).fst=(2:PencilSource) from rfl,
    show (2:DualNumber PencilSource).snd=0 from rfl,he0,ht',hs,hc] at h'
  linear_combination h'


#print axioms second_shift_46



/-- All exceptional displacements in the second pencil satisfy the
bounds required for the normalized section, for either quartic scale. -/
theorem second_shift_weighted_frame (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let T := max 1 (v z.t)
    v z.c≤T^2 ∧ v z.s*v u.r≤T*v z.f ∧
      v z.s^2*v (shiftb/ratio29+1)≤T^2 ∧ v z.s^2*v u.g≤T^3 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let T := max 1 (v z.t)
  have ht : v z.t≤T := le_max_right _ _
  have hT : 1≤T := le_max_left _ _
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  obtain ⟨hS,hsf,hA,hp,_,_,hxs,hB,hr,_,hg,_,hc⟩ :=
    second_shift_outer_frame q hq ho ha hd hf hs
  have hp0 : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hfp := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hp0)).trans_le hp
  have hf0 := (_root_.map_ne_zero v).mp hfp.ne'
  have hb1 : v u.b≤v 1 := hB.trans (map_one v).ge
  have hg1 : v u.g≤v 1 := hg.le.trans (map_one v).ge
  have hm : v z.f*v 1=v z.f := by rw [map_one,mul_one]
  have hcf : v z.c≤T^2 := by
    obtain ⟨O,L,E,W,hO,hL,hE,hW,h⟩ := second_fifth_bound_coeff q z.f 1 hf0
      one_ne_zero hf hp (map_one v).ge hA hb1 hd le_rfl hg1
    exact disp_c_bound v z.t z.c z.s z.f O L E W T ht hT hS hsf hf h2 hO hL hE hW h
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let D := sectionT Y w
  let P := pOf Y D
  let L := lOf Y D
  let Z := vOf Y D
  let W := wOf Y D
  let O := Y%ₘD
  let e := P.coeff 11
  let K := P.coeff 7-e*D.coeff 8
  let U := sevenB D Z W P
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,he,r4,r6⟩ := second_shift_46 q z.f 1 hf0
    one_ne_zero hf hp (map_one v).ge hA hb1 hd le_rfl hg1
  have hh : v secondFiniteActualH.snd≤v z.f := by
    have h := (second_shift_high_project q z.f 1 hf0 one_ne_zero
      (actualSecondHigh_a_f_small q hq ha hf).2 hp (map_one v).ge hA hb1 hd le_rfl hg1 2).1
    change v (secondFiniteActualH.snd/(z.f*1))≤1 at h
    rw [mul_one,map_div₀] at h
    exact (div_le_one₀ hfp).mp h
  have hj : v secondFiniteActualH0.snd≤v z.f :=
    (secondFinite_actual_high_bounds q z.f 1 hf hp (map_one v).ge hA hb1 hd le_rfl hg1).1.trans hm.le
  have hse : v z.s*v e.snd≤v z.f := by
    change z.x*secondFiniteActualH.snd=3*e.snd at he
    have hη : v e.snd=v z.x*v secondFiniteActualH.snd := by
      rw [←map_mul,he,map_mul,h3,one_mul]
    change v (z.x*z.s)≤v z.f at hxs
    rw [hη,←mul_assoc,mul_comm (v z.s),←map_mul]
    exact (mul_le_of_le_one_right zero_le (hh.trans hf)).trans hxs
  have hsr : v z.s*v u.r≤T*v z.f :=
    disp_r_bound v z.t z.c z.s u.r (O.coeff 11).snd secondFiniteActualH0.snd e.snd
      (W.coeff 2).fst T (v z.f) ht hT hc.le h2 (h₁.trans hm.le) hj hse h₂ r4
  have hsw := disp_b_bound v z.t z.c z.s u.r u.g (O.coeff 9).snd U.snd K.snd
    (W.coeff 1).snd (P.coeff 8).fst (Z.coeff 6).fst (Z.coeff 6*e).snd T (v z.f)
    ht hT hcf h2 hsf hsr hf (hr.trans hf) hg.le (h₃.trans (map_one v).le)
    (h₄.trans (map_one v).le) (h₅.trans hm.le) (h₆.trans (map_one v).le) h₇ h₈ r6
  have hrho : v ratio29=1 := ratio29_unit q
  have hrho0 := (_root_.map_ne_zero v).mp (show v ratio29≠0 by rw [hrho];exact one_ne_zero)
  have hsw' : v z.s^2*v (shiftb/ratio29+1)≤T^2 := by
    change (W.coeff 1).snd=3*(shiftb+ratio29) at h₉
    rw [h₉,map_mul,h3,one_mul] at hsw
    rwa [show shiftb/ratio29+1=(shiftb+ratio29)/ratio29 by rw [add_div,div_self hrho0],
      map_div₀,hrho,div_one]
  let F := shiftForm D Z W P L O 5
  let g := secondFiniteValGrade v (v z.f) (v 1) hf
  have h5 : F.good g 5 ∧ F.row w.t w.c w.s w.r w.g w.r=0 := by
    have hy : Centered Y 32 := by
      rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
      exact AffineB.F_top _
    have hL : L.coeff 5=w.g := (sectionT_ok hy w).L5
    rw [←hL]
    exact second_shift_form q z.f 1 hf0 one_ne_zero hf hp (map_one v).ge hA hb1 hd le_rfl hg1
      5 (by decide)
  obtain ⟨a0,a1,a2,a3,ac,as₀,ar₀,as₁,ar₁,az⟩ := h5.1
  obtain ⟨_,_,_,_,_,_,hT',_,hC,hS',hR⟩ := second_original_colors
  have hread := shift_odd_read F w.t w.c w.s w.r w.g hT' hC hS' hR h5.2
  refine ⟨hcf,hsr,hsw',?_⟩
  exact disp_g_bound v z.t z.c z.s u.r u.g F.O.snd F.L.snd F.D.snd F.N.snd F.Cc.snd
    F.U.snd F.V.fst F.Xs.snd F.Xr.fst F.Z.fst T (v z.f)
    ht hT hcf h2 h3 hsf hsr hf (hr.trans hf) hg.le (le_trans a0.2 (map_one v).le)
    (le_trans a1.2 (map_one v).le) (le_trans a2.2 (map_one v).le)
    (le_trans a3.2 (map_one v).le) (le_trans ac.2 (map_one v).le)
    (le_trans as₀.2 hm.le) ar₀.2 (le_trans as₁.2 hm.le) ar₁.2 (le_trans az.2 hf) hread

#print axioms second_shift_weighted_frame

end
end MultiplicationBudget.BReflection.Semilinear
