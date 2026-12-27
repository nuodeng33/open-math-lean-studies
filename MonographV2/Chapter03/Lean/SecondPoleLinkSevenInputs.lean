import SecondPoleLinkLowPair
import SecondPoleLinkFourSix
import SecondPoleLinkSharp
import SecondOriginalGap

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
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

open SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_seventh_coefficients (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t<secondV q secondOriginalEvenRow.c)
    (hs : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2*secondOriginalEvenRow.s)≤
      secondV q A)
    (hr : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2*secondOriginalOddRow.r)≤
      secondV q B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let s := z.c/z.t^2*z.s
    let r := z.c/z.t^2*u.r
    let π := z.t/z.c
    ∃ O L Q₀ E e : PencilSource, v O ≤ v A*v B ∧ v L ≤ v A*v B ∧ v Q₀ ≤ v A*v B ∧
      v E ≤ 1 ∧ z.x*secondFiniteActualH.snd=3*e ∧
      0=z.t^2*(6*e-4*secondFiniteActualH1.snd-24*(a*u.g+b*z.f)-16*(a*r+b*s)-
        8*π*(z.f*r+u.g*s))-4*z.c*secondFiniteActualH0.snd+z.c*e*E+
        O+z.t*L+z.t^2*π^2*Q₀ := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let g := secondFiniteValGrade v (v A) (v B) hA
  let π := z.t/z.c
  let σ := z.c/z.t^2
  let p : DualNumber PencilSource := ⟨π,0⟩
  let x : DualNumber PencilSource := ⟨σ*z.s,0⟩
  let y : DualNumber PencilSource := ⟨0,σ*u.r⟩
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have hc0 : z.c≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans (ht.trans hc)).ne'
  have hp : g.pure 0 p := by
    change p.snd=0 ∧ v (z.t/z.c)≤1
    exact ⟨rfl,by rw [map_div₀];exact (div_le_one₀ (zero_lt_one.trans (ht.trans hc))).mpr hc.le⟩
  have hx : g.pure 2 x := ⟨rfl,hs⟩
  have hy' : g.pure 1 y := ⟨rfl,hr⟩
  obtain ⟨_,_,_,_,_,_,ht',_,hc',hs',hr'⟩ := second_original_colors
  have hcp : w.c*p=w.t := by
    apply TrivSqZeroExt.ext
    · change z.c*(z.t/z.c)=z.t
      field_simp
    change w.c.fst*0+w.c.snd*π=w.t.snd
    rw [hc',ht',mul_zero,zero_mul,zero_add]
  have hs₀ : w.t*(p*x)=w.s := by
    apply TrivSqZeroExt.ext
    · change z.t*(π*(σ*z.s))=z.s
      unfold π σ
      field_simp
    change w.t.fst*(π*0+0*(σ*z.s))+w.t.snd*(π*(σ*z.s))=w.s.snd
    rw [ht',hs']
    ring
  have hr₀ : w.t*(p*y)=w.r := by
    apply TrivSqZeroExt.ext
    · change w.t.fst*(π*0)=w.r.fst
      rw [hr',mul_zero,mul_zero]
    change z.t*(π*(σ*u.r)+0*0)+w.t.snd*(π*0)=u.r
    rw [ht',zero_mul,zero_mul,add_zero,add_zero]
    unfold π σ
    field_simp
  have htT : SectionOK Y w T := sectionT_ok hy _
  have h₉ : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [htT.P9,htT.P11,mul_assoc]
  let e := P.coeff 11
  let O := Y%ₘT
  let J := 2*L.coeff 3+e-2*W.coeff 1*w.f-2*W.coeff 2*w.g
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  obtain ⟨hT,hO,hV,hP,hW,hL⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  obtain ⟨hX,h₀,h₁,h₂⟩ := seven_aux_grade g hT hV hW hP hL hO hx hy' hp
  have hZ : (secR Y w).coeff 7=0 := by
    have h : (secRsub Y w).coeff 7=0 := congrFun secondOriginalDual_rows_zero (7:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,(secC_center hy w).prev (by decide),
      mul_zero,sub_zero] at h
    exact h
  have hz9 : (secR Y w).coeff 9=0 := second_actual_low_vanish 9 (Or.inl rfl)
  have hz10 : (secR Y w).coeff 10=0 := second_actual_low_vanish 10 (Or.inr (Or.inl rfl))
  have hz : sevenO V W (Y%ₘdFactor T W w.t w.c (w.t*(p*x)) (w.t*(p*y)))=0 := by
    rw [hs₀,hr₀]
    change sevenO V W (secR Y w)=0
    rw [sevenO,hZ,hz9,hz10]
    ring
  have h := corrected_seven hy htT.cent htT.L7 htT.P10 h₉ w.t w.c p x y hcp
  dsimp only at h
  rw [hz,htT.L6,htT.L5] at h
  let Z := sectionT Y {w with x:=0}
  obtain ⟨hh,hv,hw,hl,h7⟩ := zero_section_shifts hy w
  change hOf Y T=hOf Y Z at hh
  change V=vOf Y Z at hv
  change W=wOf Y Z at hw
  have he : e=w.x*hOf Y Z := by rw [←hh];exact htT.P11
  have hJ : J=2*secondFiniteActualH1 := by
    change L.coeff 3=(lOf Y Z).coeff 3-half (w.x*hOf Y Z) at hl
    unfold J
    rw [hl,hw,he]
    change 2*((lOf Y Z).coeff 3-half (w.x*hOf Y Z))+w.x*hOf Y Z-
      2*(wOf Y Z).coeff 1*w.f-2*(wOf Y Z).coeff 2*w.g=
      2*((lOf Y Z).coeff 3-(wOf Y Z).coeff 2*w.g-(wOf Y Z).coeff 1*w.f)
    linear_combination -(two_half (w.x*hOf Y Z))
  have h₇ : P.coeff 7-e*V.coeff 4=secondFiniteActualH0 := by
    change P.coeff 7=secondFiniteActualH0+w.x*hOf Y Z*(vOf Y Z).coeff 4 at h7
    rw [h7,he,hv,add_sub_cancel_right]
  have hslot (k : Fin 31) : Y.coeff k.val=secondDualTargetLabels secondOriginalTargetLabels k := by
    simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬k.val=32 by omega,ite_false,zero_add]
  have h30 : Y.coeff 30=(⟨secondOriginalTargetLabels 30,0⟩:DualNumber PencilSource) := hslot 30
  have h29 : Y.coeff 29=(⟨0,secondOriginalTargetLabels 29⟩:DualNumber PencilSource) := hslot 29
  have hA' : A'.fst=8*actualSecondShiftedA := by
    obtain ⟨v6,_,w2,_,_⟩ := actual_second_H_constant hy w
    change V.coeff 6=Y.coeff 30-2*w.a at v6
    change W.coeff 2=3*w.a-Y.coeff 30 at w2
    unfold A'
    rw [w2,v6,h30,actualSecondShiftedA,map_div₀,map_ofNat,map_ofNat]
    change 2*(3*z.a-secondOriginalTargetLabels 30)-
      (secondOriginalTargetLabels 30-2*z.a)=8*(z.a-3/8*secondOriginalTargetLabels 30)
    ring
  have hB' : B'.snd=8*secondFiniteShiftedB := by
    obtain ⟨_,v5,_,w1,_⟩ := actual_second_H_constant hy w
    change V.coeff 5=Y.coeff 29-2*w.b at v5
    change W.coeff 1=3*w.b-Y.coeff 29 at w1
    unfold B'
    rw [w1,v5,h29,secondFiniteShiftedB,map_div₀,map_ofNat,map_ofNat]
    change 2*(3*u.b+0*w.b.fst-secondOriginalTargetLabels 29)+
      0*(3*w.b-⟨0,secondOriginalTargetLabels 29⟩).fst-
      (secondOriginalTargetLabels 29-(2*u.b+0*w.b.fst))=8*(u.b-3/8*secondOriginalTargetLabels 29)
    ring
  have hA₀ : A'.snd=0 := by
    have hw0 : (W.coeff 2).snd=0 := (hW 2).1
    have hv0 : (V.coeff 6).snd=0 := (hV 6).1
    change 2*(W.coeff 2).snd+0*(W.coeff 2).fst-(V.coeff 6).snd=0
    rw [hw0,hv0]
    ring
  have hB₀ : B'.fst=0 := by
    have hw0 : (W.coeff 1).fst=0 := (hW 1).1
    have hv0 : (V.coeff 5).fst=0 := (hV 5).1
    change 2*(W.coeff 1).fst-(V.coeff 5).fst=0
    rw [hw0,hv0]
    ring
  have he0 : e.fst=0 := (hP 11).1
  have hH : 3*hOf Y Z=secondFiniteActualH :=
    (actual_second_H_constant hy {w with x:=0}).2.2.2.2
  have hξ : z.x*secondFiniteActualH.snd=3*e.snd := by
    have h' : w.x*secondFiniteActualH=3*e := by rw [he,←hH];ring
    have hh' := congrArg TrivSqZeroExt.snd h'
    change z.x*secondFiniteActualH.snd+w.x.snd*secondFiniteActualH.fst=
      3*e.snd+0*e.fst at hh'
    rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,zero_mul,zero_mul,add_zero,add_zero] at hh'
    exact hh'
  have heq := seventh_scalar p w.t w.c A' B' w.f w.g x y e J (P.coeff 7-e*V.coeff 4)
    (sevenX V W) (sevenO V W O) (sevenLin T V W P (p*x) (p*y)) (sevenQuad T V W x y)
    rfl ht' hc' hA₀ hB₀ rfl rfl he0 h
  rw [hA',hB',hJ,h₇,
    show (2*secondFiniteActualH1).snd=2*secondFiniteActualH1.snd+0*secondFiniteActualH1.fst from rfl,
    zero_mul,add_zero] at heq
  refine ⟨(sevenO V W O).snd,(sevenLin T V W P (p*x) (p*y)).snd,(sevenQuad T V W x y).snd,
    (sevenX V W).fst,e.snd,h₀.2,h₁.2,h₂.2,hX.2,hξ,?_⟩
  change 0=w.t.fst^2*(6*e.snd-4*secondFiniteActualH1.snd-
    24*(actualSecondShiftedA*w.g.snd+secondFiniteShiftedB*w.f.fst)-
    16*(actualSecondShiftedA*y.snd+secondFiniteShiftedB*x.fst)-
    8*p.fst*(w.f.fst*y.snd+w.g.snd*x.fst))-4*w.c.fst*secondFiniteActualH0.snd+
    w.c.fst*e.snd*(sevenX V W).fst+(sevenO V W O).snd+
    w.t.fst*(sevenLin T V W P (p*x) (p*y)).snd+w.t.fst^2*p.fst^2*(sevenQuad T V W x y).snd
  linear_combination heq

#print axioms second_seventh_coefficients

end
end MultiplicationBudget.BReflection.Semilinear

