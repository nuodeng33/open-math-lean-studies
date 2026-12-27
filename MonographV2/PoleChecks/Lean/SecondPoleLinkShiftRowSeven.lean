import SecondPoleLinkShiftPureRows
import SecondPoleLinkFarInput
import SecondPoleLinkShiftFourth
import SecondPoleLinkShiftTCoeff

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftMixRow1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftMixRow2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftMixRow3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftMixRow4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftMixRow5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftMixRow6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftMixRow7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftMixRow8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftMixRow9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_disp_mixed_read (q : SecondActualPrime) (A B : PencilSource)
    (F : DispBounds q A B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let x := z.x
    let H := secondFiniteActualH.snd
    let J := secondFiniteActualH1.snd
    let M := v A*v B
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    ∃ c₀ c₁ c₂ : PencilSource, c₀=3*(farCoeff (vOf Y T) (wOf Y T) secondPureIntercept).snd ∧
      v c₀≤M ∧ v c₁≤M ∧ v c₂≤M ∧
      c₀+c₁*x+c₂*x^2+(1920*a*b-8*H)*x^3+
        (24*J+72*(a*u.g+b*z.f)-12*(x*H))*z.u-x*(-120*(a*u.r+b*z.s))=0 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let g := secondFiniteValGrade v (v A) (v B) F.small.le
  let J := Y/ₘT
  let U := wbar V W
  let R₀ := shiftR0 J V
  let R₁ := shiftR1 J V U
  let R₂ := shiftR2 J V U
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have hA0 := F.ha0
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨hT,_,hV,_,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le F.param
    F.big F.a F.b F.d F.f F.g
  have hTarget : g.Good Y := secondFinite_target_grade q A B F.small.le F.param F.big
  obtain ⟨h₀,h₁,h₂⟩ := pure_reciprocal_pair g hy ht.cent hTarget hT hV hW
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  obtain ⟨hA',hB',hA₀,hB₀,hξ,hJ',_⟩ :=
    second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  have hh : 3*(hOf Y T).snd=secondFiniteActualH.snd := by
    have h : 3*hOf Y T=secondFiniteActualH := (actual_second_H_constant hy w).2.2.2.2
    have hh := congrArg TrivSqZeroExt.snd h
    change 3*(hOf Y T).snd+0*(hOf Y T).fst=secondFiniteActualH.snd at hh
    rwa [zero_mul,add_zero] at hh
  have h6 : (secS Y w).coeff 6=0 := congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have h5 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  have h3 : (secS Y w).coeff 3=0 := congrFun secondOriginalDual_rows_zero (3:Fin 11)
  have h := far_scalar w.x w.u (farCoeff V W R₀) (farCoeff V W R₁) (farCoeff V W R₂)
    A' B' w.f w.g w.s w.r (tenJ W P L) (P.coeff 11) (hOf Y T)
    actualSecondShiftedA secondFiniteShiftedB secondFiniteActualH.snd secondFiniteActualH1.snd
    secondFiniteActualX_snd_zero secondFiniteActualU_snd_zero hA₀ hB₀ hA' hB' hJ' hh hξ
    (far_cubic hy w h6 h5 h3)
  have aux (R : (DualNumber PencilSource)[X]) (hR : g.Good R) :
      v (3*(farCoeff V W R).snd)≤v A*v B := by
    rw [map_mul,show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul]
    exact (farCoeff_good g hV hW hR).2
  exact ⟨_,_,_,rfl,aux R₀ h₀,aux R₁ h₁,aux R₂ h₂,h⟩


#print axioms second_disp_mixed_read



open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.fifth_zero {q : SecondActualPrime} (w : SecondShiftBand q) :
    DispRed q ((secondPureIntercept.coeff 5).snd/ratio29) 0 := by
  have h : DispRed q secondDispScale 0 := DispRed.small w.bounds.small
  have hs := w.s_ne
  have hb := w.bounds.hb0
  refine (w.scaled_pure.2.mul (h.pow 2)).via ?_ (by ring)
  unfold secondDispScale
  field_simp

theorem SecondShiftBand.third_residue {q : SecondActualPrime} (w : SecondShiftBand q) :
    let m := fun p=>dispValue (secondDispArgs q) p
    DispRed q ((secondPureIntercept.coeff 3).snd/secondDispScale/ratio29)
      (m dispSourceC+3*m dispSourceB) := by
  let Y := secondOriginalDualTarget
  let T := dispBaseT
  let V := dispBaseV
  let P := dispBaseP
  let D := V.coeff 0-V.coeff 5*V.coeff 3
  let v := secondV q
  have hy : Centered Y 32 := by
    change Centered secondOriginalDualTarget 32
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y secondOriginalDualRow T := sectionT_ok hy _
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [hT.P9,hT.P11,mul_assoc]
  have he := low_cut_intercept hy hT.cent hT.P10 h9 0
  change cut V P 3=secondPureIntercept.coeff 3+P.coeff 11*D at he
  have hh : secondDispHigh 3=cut V P 3 := by
    change dispIntercept (vOf Y (finiteLowT Y secondDispInput secondDispEta))
      (pOf Y (finiteLowT Y secondDispInput secondDispEta)) 3=cut V P 3
    rw [second_disp_section.2]
    change P.coeff 3-V.coeff 3*P.coeff 8=P.coeff 3-P.coeff 8*V.coeff 3
    rw [mul_comm]
  have hi := w.high_entries.2.2.2
  have h₁ : DispRed q ((P.coeff 11).snd/secondDispScale/ratio29) 0 := by
    apply DispRed.small
    have h := w.bounds.e
    rw [second_disp_section.1] at h
    rw [div_div,map_div₀,map_mul]
    exact (div_lt_one₀ (zero_le.trans_lt h)).mpr h
  have h₂ : v D.fst≤1 := by
    unfold D
    rw [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,show (V.coeff 5).fst=0 from
      (w.grade.2.1 5).1,zero_mul,sub_zero]
    exact (w.grade.2.1 0).2
  have hx : (secondDispHigh 3).snd=(secondPureIntercept.coeff 3).snd+(P.coeff 11).snd*D.fst := by
    rw [hh,he,TrivSqZeroExt.snd_add]
    change _+((P.coeff 11).fst*D.snd+(P.coeff 11).snd*D.fst)=_
    rw [show (P.coeff 11).fst=0 from (w.grade.2.2.1 11).1,zero_mul,zero_add]
  refine (hi.sub (h₁.mul (DispRed.here h₂))).via ?_ (by rw [zero_mul,sub_zero])
  rw [hx]
  ring

theorem disp_far_scalar {K : Type} [Field K] (r t d g v a b : K)
    (hb : b≠0) (h : r=8*d-t*g-24*b*v) :
    3*r/a/b=3*(8*(d/a/b)-t/a*(g/b)-24*(v/a)) := by
  rw [h]
  linear_combination -72*(v/a)*(mul_inv_cancel₀ hb)

#print axioms disp_far_scalar

theorem SecondShiftBand.mixed_intercept {q : SecondActualPrime} (w : SecondShiftBand q) :
    let V := dispBaseV
    let W := dispBaseW
    let R := secondPureIntercept
    DispRed q (3*(farCoeff V W R).snd/secondDispScale/ratio29)
      (24*dispValue (secondDispArgs q) dispSourceC) := by
  let V := dispBaseV
  let W := dispBaseW
  let R := secondPureIntercept
  let B := ratio29
  obtain ⟨_,hv,_,hw,_⟩ := w.grade
  obtain ⟨_,_,_,_,_,_,_,_,h30,h30',h29,h29',_⟩ :=
    second_dual_heads (hw 2).1 (hw 1).1 (hv 6).1 (hv 5).1
  change (top30 V W).fst=secondOriginalTargetLabels 30 at h30
  change (top30 V W).snd=0 at h30'
  change (top29 V W).fst=0 at h29
  change (top29 V W).snd=secondOriginalTargetLabels 29 at h29'
  have h : (farCoeff V W R).snd=8*(R.coeff 3).snd-
      secondOriginalTargetLabels 30*(R.coeff 5).snd-24*B*(R.coeff 6).fst := by
    unfold farCoeff
    simp only [TrivSqZeroExt.snd_sub,
      show ∀ a b : DualNumber PencilSource, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
      h30,h30',h29,h29',show (8:DualNumber PencilSource).snd=0 from rfl,
      show (8:DualNumber PencilSource).fst=(8:PencilSource) from rfl,zero_mul,zero_add,add_zero]
    unfold B ratio29
    ring
  have h3 : DispRed q 3 3 := DispRed.num q 3
  have h8 : DispRed q 8 8 := DispRed.num q 8
  have h24 : DispRed q 24 24 := DispRed.num q 24
  refine (h3.mul (((h8.mul w.third_residue).sub
    (w.head_entries.1.mul w.fifth_zero)).sub (h24.mul w.sixth))).via ?_ (by ring)
  exact disp_far_scalar _ _ _ _ _ _ _ w.bounds.hb0 h

#print axioms SecondShiftBand.fifth_zero
#print axioms SecondShiftBand.third_residue
#print axioms SecondShiftBand.mixed_intercept

end
end MultiplicationBudget.BReflection.Semilinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {K : Type} [Field K]

theorem disp_mix_scaled (s x u f g r a b H J c₀ c₁ c₂ A B : K)
    (hA : A=s⁻¹) (_hs : s≠0) (hb : B≠0)
    (h : c₀+c₁*x+c₂*x^2+(1920*a*b-8*H)*x^3+
        (24*J+72*(a*g+b*f)-12*(x*H))*u-x*(-120*(a*r+b*s))=0) :
    c₀/A/B+c₁/A/B*x+c₂/A/B*x^2+(1920*(a/A)*(b/B)-8*(H/(A*B)))*x^3+
      (24*(J/(A*B))+72*((a/A)*(g/B)+(b/B)*(f/A))-12*(x*(H/(A*B))))*u+
      120*(x*(a/A)*(r/B)+(s^2*x)*(b/B))=0 := by
  subst A
  linear_combination (norm := (field_simp;ring)) s/B*h

#print axioms disp_mix_scaled
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftMixRow10 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftMixRow11 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftMixRow12 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftMixRow13 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftMixRow14 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftMixRow15 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftMixRow16 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftMixRow17 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftMixRow18 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.shifted_small {q : SecondActualPrime} (w : SecondShiftBand q) :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let B := ratio29
    DispRed q z.x 0 ∧ DispRed q (u.r/B) 0 ∧
    DispRed q (u.g/B) 0 ∧ DispRed q (secondFiniteShiftedB/B) (-1) := by
  have hA : DispRed q secondDispScale 0 := DispRed.small w.bounds.small
  obtain ⟨_,_,hg,hx,_,_,_,_,hr⟩ := w.read_norm
  have hs := w.s_ne
  have hb := w.bounds.hb0
  refine ⟨?_,?_,?_,?_⟩
  · refine (hx.mul (hA.pow 2)).via ?_ (by ring)
    unfold secondDispScale
    field_simp
  · refine (hr.mul (hA.pow 2)).via ?_ (by ring)
    unfold secondDispScale
    field_simp
  · refine (hg.mul (hA.pow 2)).via ?_ (by ring)
    unfold secondDispScale
    field_simp
  have hβ := (second_shift_scales q w.good w.a w.d w.f w.s).2.2.2.1
  rw [shiftb_physical] at hβ
  have h1 : DispRed q 1 1 := by simpa only [Nat.cast_one] using DispRed.num q 1
  exact ((DispRed.small hβ).sub h1).via (by ring) (by ring)

theorem SecondShiftBand.HJ {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let M := secondDispScale*ratio29
    DispRed q (secondFiniteActualH1.snd/M) (dispValue x biProjectedRow1) ∧
    secondV q (secondFiniteActualH.snd/M)≤1 := by
  let h := w.bounds
  have hproj := second_shift_high_project q secondDispScale ratio29 h.ha0 h.hb0 h.small h.param
    h.big h.a h.b h.d h.f h.g
  exact ⟨⟨(hproj 1).1,w.high_values.2.symm⟩,(hproj 2).1⟩

theorem SecondShiftBand.row3 {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    dispValue x dispSourceC+x 6*(dispValue x biProjectedRow1-3*x 2)-5*x 4=0 := by
  let A := secondDispScale
  let B := ratio29
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let H := secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  obtain ⟨c₀,c₁,c₂,h₀,_,h₁,h₂,h⟩ := second_disp_mixed_read q A B w.bounds
  have h' := disp_mix_scaled z.s z.x z.u z.f u.g u.r a b H J c₀ c₁ c₂ A B rfl
    w.s_ne w.bounds.hb0 h
  obtain ⟨hx,hr,hg,hb⟩ := w.shifted_small
  obtain ⟨_,hf,_,hX,_,hu,_⟩ := w.read_norm
  have hc0 := w.mixed_intercept
  dsimp only at hc0
  change c₀=3*(farCoeff dispBaseV dispBaseW secondPureIntercept).snd at h₀
  rw [←h₀] at hc0
  have hM := mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr w.bounds.ha0))
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr w.bounds.hb0))
  have hsmall (d : PencilSource) (hd : v d≤v A*v B) : v (d/A/B)≤1 := by
    rw [div_div,map_div₀,map_mul]
    exact (div_le_one₀ hM).mpr hd
  have hc1 := DispRed.here (hsmall _ h₁)
  have hc2 := DispRed.here (hsmall _ h₂)
  have ha := w.alpha
  have hh := DispRed.here w.HJ.2
  have hj := w.HJ.1
  have t₀ := (hc0.add (hc1.mul hx)).add (hc2.mul (hx.pow 2))
  have t₁ := ((((DispRed.num q 1920).mul ha).mul hb).sub ((DispRed.num q 8).mul hh)).mul (hx.pow 3)
  have t₂ := (((DispRed.num q 24).mul hj).add ((DispRed.num q 72).mul
    ((ha.mul hg).add (hb.mul hf)))).sub ((DispRed.num q 12).mul (hx.mul hh))
  have t₃ := (DispRed.num q 120).mul (((hx.mul ha).mul hr).add (hX.mul hb))
  have result := (((t₀.add t₁).add (t₂.mul hu)).add t₃).vanish h'
  dsimp only
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),
    mul_zero,zero_mul,add_zero,zero_add,sub_zero] at result
  linear_combination result/24

#print axioms SecondShiftBand.shifted_small
#print axioms SecondShiftBand.HJ
#print axioms SecondShiftBand.row3

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {K : Type} [Field K]

theorem disp_odd_row (m m10 m9 a b t s r f d : DualNumber K) (p : ShiftForm (DualNumber K))
    (ha : a.fst=0) (hb : b.snd=0) (ht : t.snd=0) (hs : s.snd=0) (hr : r.fst=0)
    (h : m-a*m10-b*m9+s*(p.U+t*p.Xs)+r*(p.V+t*p.Xr)+s*r*p.Z-s^2*f-3*t^2*d=0) :
    m.snd-a.snd*m10.fst-b.fst*m9.snd+s.fst*(p.U.snd+t.fst*p.Xs.snd)+
      r.snd*(p.V.fst+t.fst*p.Xr.fst)+s.fst*r.snd*p.Z.fst-s.fst^2*f.snd-
      3*t.fst^2*d.snd=0 := by
  have he := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_zero,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    show (3:DualNumber K).snd=0 from rfl,show (3:DualNumber K).fst=(3:K) from rfl,
    pow_two,ha,hb,ht,hs,hr,mul_zero,zero_mul,add_zero,zero_add] at he
  simpa only [pow_two] using he

theorem disp_scale_seven (m7 m10 m9 v5 v6 t s r U V Xs Xr Z A B : K)
    (hA : A=s⁻¹) (_hs : s≠0) (hb : B≠0)
    (h : m7-v5*m10-v6*m9+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z=0) :
    m7/A/B-v5/B*(m10/A)-v6/A*(m9/B)+(s^2*U/B+t*(s^2*Xs/B))+
      (s^2*r/B)*A*(V+t*Xr)+(s^2*r/B)*Z=0 := by
  subst A
  linear_combination (norm := (field_simp;ring)) s/B*h

theorem disp_scale_five (m5 m10 m9 v3 v4 v5 v6 t s r g U V Xs Xr Z A B : K)
    (hA : A=s⁻¹) (_hs : s≠0) (hb : B≠0)
    (h : m5-(v3-v6*v5)*m10-v4*m9+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z-s^2*g-3*t^2*r=0) :
    m5/B-(v3/B-v6*(v5/B))*((m10/A)*A)-v4*(m9/B)+(U/A/B+t*(Xs/A/B))+
      r/B*(V+t*Xr)+(s^2*r/B)*A*Z-s^2*g/B-3*t^2*(r/B)=0 := by
  subst A
  linear_combination (norm := (field_simp;ring)) 1/B*h

#print axioms disp_odd_row
#print axioms disp_scale_seven
#print axioms disp_scale_five
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftRowSeven1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftRowSeven2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftRowSeven3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftRowSeven4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftRowSeven5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftRowSeven6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftRowSeven7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftRowSeven8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftRowSeven9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_disp_base_ok :
    Centered secondOriginalDualTarget 32 ∧
      SectionOK secondOriginalDualTarget secondOriginalDualRow dispBaseT := by
  have hy : Centered secondOriginalDualTarget 32 := by
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  exact ⟨hy,sectionT_ok hy _⟩

theorem SecondShiftBand.odd7 {q : SecondActualPrime} (w : SecondShiftBand q) :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let V := dispBaseV
    let M := secondDispLow
    let F := secondShiftFormAt 7
    (M.coeff 7).snd-(V.coeff 5).snd*(M.coeff 10).fst-(V.coeff 6).fst*(M.coeff 9).snd+
      z.s*(F.U.snd+z.t*F.Xs.snd)+u.r*(F.V.fst+z.t*F.Xr.fst)+z.s*u.r*F.Z.fst=0 := by
  let V := dispBaseV
  let F := secondShiftFormAt 7
  let z := secondOriginalDualRow
  let M := secondDispLow
  have hv7 : V.coeff 7=0 := (v_top second_disp_base_ok.1 second_disp_base_ok.2.cent).prev (by decide)
  have hl7 : dispBaseL.coeff 7=0 := second_disp_base_ok.2.L7
  obtain ⟨_,_,_,_,_,_,ht,_,_,hs,hr⟩ := second_original_colors
  have hx := w.middle_eq 7 (by decide)
  dsimp only at hx
  change M.coeff 7-(V.coeff 5-V.coeff 6*V.coeff 7)*M.coeff 10-V.coeff 6*M.coeff 9+
    z.s*(F.U+z.t*F.Xs)+z.r*(F.V+z.t*F.Xr)+z.s*z.r*F.Z-z.s^2*dispBaseL.coeff 7-
    3*z.t^2*(if (7:ℕ)=5 then z.r else 0)=0 at hx
  rw [hv7,mul_zero,sub_zero,hl7,ite_eq_right (by decide : (7:ℕ)≠5)] at hx
  have h := disp_odd_row (M.coeff 7) (M.coeff 10) (M.coeff 9) (V.coeff 5) (V.coeff 6)
    z.t z.s z.r 0 0 F (w.grade.2.1 5).1 (w.grade.2.1 6).1 ht hs hr hx
  rw [TrivSqZeroExt.snd_zero,mul_zero,sub_zero,mul_zero,sub_zero] at h
  exact h

theorem SecondShiftBand.odd5 {q : SecondActualPrime} (w : SecondShiftBand q) :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let V := dispBaseV
    let M := secondDispLow
    let F := secondShiftFormAt 5
    (M.coeff 5).snd-((V.coeff 3).snd-(V.coeff 6).fst*(V.coeff 5).snd)*(M.coeff 10).fst-
      (V.coeff 4).fst*(M.coeff 9).snd+z.s*(F.U.snd+z.t*F.Xs.snd)+u.r*(F.V.fst+z.t*F.Xr.fst)+
      z.s*u.r*F.Z.fst-z.s^2*u.g-3*z.t^2*u.r=0 := by
  let V := dispBaseV
  let z := secondOriginalDualRow
  let M := secondDispLow
  let F := secondShiftFormAt 5
  have hv := w.grade.2.1
  have h5 : (V.coeff 5).fst=0 := (hv 5).1
  have h3 : (V.coeff 3).fst=0 := (hv 3).1
  have ha : (V.coeff 3-V.coeff 6*V.coeff 5).fst=0 := by
    rw [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,h3,h5,mul_zero,sub_zero]
  have ha' : (V.coeff 3-V.coeff 6*V.coeff 5).snd=
      (V.coeff 3).snd-(V.coeff 6).fst*(V.coeff 5).snd := by
    rw [TrivSqZeroExt.snd_sub,DualNumber.snd_mul,h5,mul_zero,add_zero]
  obtain ⟨_,_,_,_,_,_,ht,_,_,hs,hr⟩ := second_original_colors
  have h := disp_odd_row (M.coeff 5) (M.coeff 10) (M.coeff 9)
    (V.coeff 3-V.coeff 6*V.coeff 5) (V.coeff 4)
    z.t z.s z.r (dispBaseL.coeff 5) z.r F ha (hv 4).1 ht hs hr (w.middle_eq 5 (by decide))
  rw [ha',show dispBaseL.coeff 5=z.g from second_disp_base_ok.2.L5] at h
  exact h

#print axioms second_disp_base_ok
#print axioms SecondShiftBand.odd7
#print axioms SecondShiftBand.odd5



open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.seven_coeff {q : SecondActualPrime} (w : SecondShiftBand q) :
    let P := dispBaseP
    let V := dispBaseV
    let T := dispBaseT
    let F := secondShiftFormAt 7
    let e := (P.coeff 11).snd
    F.U.snd+(secondPureIntercept.coeff 5).snd=(V.coeff 6).fst*
      ((P.coeff 7).snd-e*(T.coeff 8).fst)+e*((T.coeff 6).fst-(V.coeff 2).fst) ∧
    F.Xs.snd= -2*secondOriginalOddRow.g ∧
    F.Z.fst=2*((V.coeff 4).fst-(V.coeff 6).fst*(V.coeff 6).fst) := by
  let Y := secondOriginalDualTarget
  let T := dispBaseT
  let V := dispBaseV
  let P := dispBaseP
  let F := secondShiftFormAt 7
  obtain ⟨hy,hT⟩ := second_disp_base_ok
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [hT.P9,hT.P11,mul_assoc]
  obtain ⟨_,_,_,_,hu,hz⟩ := disp_special_coeff hy hT.cent hT.L7 hT.P10 h9
  have hx : F.Xs= -2*dispBaseL.coeff 5 :=
    (shift_seven_coeff (T:=T) (P:=P) (L:=dispBaseL) (O:=Y%ₘT)
      (v_top hy hT.cent) (w_top hy hT.cent)).2.1
  have e0 : (P.coeff 11).fst=0 := (w.grade.2.2.1 11).1
  have h5 : (V.coeff 5).fst=0 := (w.grade.2.1 5).1
  have h6 : (V.coeff 6).snd=0 := (w.grade.2.1 6).1
  change F.U+secondPureIntercept.coeff 5=V.coeff 6*(P.coeff 7-P.coeff 11*T.coeff 8)+
    P.coeff 11*(T.coeff 6-V.coeff 2+V.coeff 5*V.coeff 5-V.coeff 5*T.coeff 9) at hu
  have hu' := congrArg TrivSqZeroExt.snd hu
  simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    show ∀ x y : DualNumber PencilSource, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    h6,h5,e0,zero_mul,zero_add,add_zero,sub_zero] at hu'
  refine ⟨hu',?_,?_⟩
  · rw [show dispBaseL.coeff 5=secondOriginalDualRow.g from hT.L5] at hx
    change F.Xs.snd=_
    rw [hx]
    change -2*secondOriginalOddRow.g+(-0)*secondOriginalDualRow.g.fst=_
    rw [neg_zero,zero_mul,add_zero]
  exact congrArg TrivSqZeroExt.fst hz

#print axioms SecondShiftBand.seven_coeff



open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.seven_norm {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let F := secondShiftFormAt 7
    let z := secondOriginalEvenRow
    let B := ratio29
    DispRed q (z.s^2*F.U.snd/B)
      (x 4*dispValue x chartPacked044Value681+x 3*x 6) ∧
    DispRed q (z.s^2*F.Xs.snd/B) (-2*x 3) ∧
    DispRed q F.Z.fst (2*(x 13-2*x 24)) := by
  let v := secondV q
  let V := dispBaseV
  let T := dispBaseT
  let F := secondShiftFormAt 7
  let B := ratio29
  let z := secondOriginalEvenRow
  let a := (V.coeff 6).fst
  obtain ⟨hU,hX,hZ⟩ := w.seven_coeff
  obtain ⟨he,h7,_⟩ := w.tight_heads
  have h2 : DispRed q 2 2 := DispRed.num q 2
  have ha : DispRed q a 0 := DispRed.small ((w.grade.2.1 6).2.trans_lt w.bounds.small)
  have ht6 : DispRed q (T.coeff 6).fst 0 :=
    DispRed.small ((w.grade.1 6).2.trans_lt w.bounds.small)
  have hv2 : DispRed q (V.coeff 2).fst 0 :=
    DispRed.small ((w.grade.2.1 2).2.trans_lt w.bounds.small)
  have hd := DispRed.here (show v (T.coeff 8).fst≤1 from (w.grade.1 8).2)
  have hg := w.read_norm.2.2.1
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have h := ((ha.mul (h7.sub (he.mul hd))).add (he.mul (ht6.sub hv2))).sub w.scaled_pure.2
    refine h.via ?_ (by ring)
    change z.s^2*F.U.snd/B=_
    rw [eq_sub_of_add_eq hU]
    ring
  · have hn : DispRed q (-2) (-2) := by
      exact ((DispRed.small (show v 0<1 by rw [map_zero];exact zero_lt_one)).sub h2).via
        (by ring) (by ring)
    refine (hn.mul hg).via ?_ rfl
    rw [hX]
    ring
  refine (h2.mul (w.fourth.sub (ha.mul ha))).via hZ (by ring)

theorem SecondShiftBand.row7 {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let m := fun p=>dispValue x p
    m biProjectedRow6-2*m biProjectedRow4+
      2*(x 0*m biProjectedRow5)+x 4*m chartPacked044Value681+
      x 3*(x 6-2*x 5)+2*(x 13*x 9-2*(x 24*x 9))=0 := by
  let M := secondDispLow
  let V := dispBaseV
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let A := secondDispScale
  let B := ratio29
  let F := secondShiftFormAt 7
  let H := w.bounds
  obtain ⟨_,_,_,_,_,_,hV,_,hXr,_⟩ := (second_shift_form q A B H.ha0 H.hb0 H.small.le H.param
    H.big H.a H.b H.d H.f H.g 7 (by decide)).1
  have hk : DispRed q F.V.fst 0 := DispRed.small (hV.2.trans_lt H.small)
  have hl : DispRed q F.Xr.fst 0 := DispRed.small (hXr.2.trans_lt H.small)
  have hA : DispRed q A 0 := DispRed.small H.small
  obtain ⟨_,_,_,_,ht,_,_,_,hr⟩ := w.read_norm
  obtain ⟨_,h10,h9,h7,_⟩ := w.low_entries
  obtain ⟨_,h6,h5,_⟩ := w.head_entries
  obtain ⟨hU,hX,hZ⟩ := w.seven_norm
  have h := disp_scale_seven (M.coeff 7).snd (M.coeff 10).fst (M.coeff 9).snd
    (V.coeff 5).snd (V.coeff 6).fst z.t z.s u.r F.U.snd F.V.fst F.Xs.snd F.Xr.fst F.Z.fst
    A B rfl w.s_ne H.hb0 w.odd7
  have a := (h7.sub (h5.mul h10)).sub (h6.mul h9)
  have b := hU.add (ht.mul hX)
  have c := (hr.mul hA).mul (hk.add (ht.mul hl))
  have result := (((a.add b).add c).add (hr.mul hZ)).vanish h
  dsimp only
  linear_combination result

#print axioms SecondShiftBand.seven_norm
#print axioms SecondShiftBand.row7

end
end MultiplicationBudget.BReflection.Semilinear
