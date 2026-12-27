import SecondPoleLinkNearFrame
import SecondPoleLinkNearWeight
import SecondPoleLinkTenLabels
import SecondPoleLinkDualHeads

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 5500000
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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


theorem second_near_mixed (q : SecondActualPrime) (A B : PencilSource) (hF : SecondNearFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.c≤secondV q secondOriginalEvenRow.t) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v (actualSecondShiftedA*secondFiniteShiftedB)<v A*v B ∧
    v trueParam<v A*v B ∧
    v (2*(z.x*secondFiniteActualH.snd)-4*secondFiniteActualH1.snd)<v A*v B := by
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
  let g := secondFiniteValGrade v (v A) (v B) hF.small.le
  let x : DualNumber PencilSource := ⟨z.s/z.t,0⟩
  let y : DualNumber PencilSource := ⟨0,u.r/z.t⟩
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have hx : g.pure 2 x := ⟨rfl,hF.s⟩
  have hy' : g.pure 1 y := ⟨rfl,hF.r⟩
  obtain ⟨_,_,_,_,_,_,ht',_,hc',hs',hr'⟩ := second_original_colors
  have hs₀ : w.t*x=w.s := by
    apply TrivSqZeroExt.ext
    · change z.t*(z.s/z.t)=z.s
      field_simp
    change w.t.fst*0+w.t.snd*(z.s/z.t)=w.s.snd
    rw [ht',hs',mul_zero,zero_mul,zero_add]
  have hr₀ : w.t*y=w.r := by
    apply TrivSqZeroExt.ext
    · change w.t.fst*0=w.r.fst
      rw [hr',mul_zero]
    change z.t*(u.r/z.t)+w.t.snd*0=u.r
    rw [mul_zero,add_zero]
    field_simp
  have hA0 := (_root_.map_ne_zero v).mp hF.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le hF.big).ne'
  have htT : SectionOK Y w T := sectionT_ok hy _
  have h₉ : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [htT.P9,htT.P11,mul_assoc]
  let e := P.coeff 11
  let O := Y%ₘT
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  obtain ⟨hT,hO,hV,hP,hW,hL⟩ := second_undisplaced_grade q A B hA0 hB0 hF.small.le hF.param
    hF.big hF.a hF.b hd hF.f hF.g
  have hf₀ : L.coeff 6=w.f := htT.L6
  have hg₀ : L.coeff 5=w.g := htT.L5
  obtain ⟨hA',hB',hA₀,hB₀,hξ,hJ',_,_,_,_,_,_,hz⟩ :=
    second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  change A'.fst=8*actualSecondShiftedA at hA'
  change B'.snd=8*secondFiniteShiftedB at hB'
  change A'.snd=0 at hA₀
  change B'.fst=0 at hB₀
  change z.x*secondFiniteActualH.snd=3*e.snd at hξ
  change (tenJ W P L).snd=2*secondFiniteActualH1.snd at hJ'
  change 3*(tenTop V W).snd=8*(trueParam*secondN)-192*actualSecondShiftedA*secondFiniteShiftedB at hz
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  let M := v A*v B
  have hm : 0<M := mul_pos hF.pos (zero_lt_one.trans_le hF.big)
  have hj' : v (tenJ W P L).snd≤M := by
    rw [hJ',map_mul,h2,one_mul]
    exact (secondFinite_actual_high_bounds q A B hF.small.le hF.param hF.big
      hF.a hF.b hd hF.f hF.g).2
  let U := A'*L.coeff 5+B'*L.coeff 6
  let R := A'*y+B'*x
  let S := L.coeff 6*y+L.coeff 5*x
  obtain ⟨hab,hu,hr,hs⟩ := near_cross v actualSecondShiftedA secondFiniteShiftedB z.f u.g
    (z.s/z.t) (u.r/z.t) _ _ hF.alpha hF.beta hF.f hF.g hF.s hF.r hF.product hF.missA hF.missB
  have hU : v U.snd<M := by
    have h' : U.snd=8*(actualSecondShiftedA*u.g+secondFiniteShiftedB*z.f) := by
      rw [show U=A'*L.coeff 5+B'*L.coeff 6 from rfl,hf₀,hg₀]
      change A'.fst*u.g+A'.snd*w.g.fst+(B'.fst*w.f.snd+B'.snd*z.f)=_
      rw [hA',hB',hA₀,hB₀]
      ring
    rw [h',map_mul,h8,one_mul]
    exact hu
  have hR : v R.snd<M := by
    have h' : R.snd=8*(actualSecondShiftedA*(u.r/z.t)+secondFiniteShiftedB*(z.s/z.t)) := by
      change A'.fst*(u.r/z.t)+A'.snd*0+(B'.fst*0+B'.snd*(z.s/z.t))=_
      rw [hA',hB']
      ring
    rw [h',map_mul,h8,one_mul]
    exact hr
  have hS : v S.snd<M := by
    unfold S
    rw [hf₀,hg₀]
    change v (z.f*(u.r/z.t)+w.f.snd*0+(w.g.fst*0+u.g*(z.s/z.t)))<M
    rw [mul_zero,mul_zero,add_zero,zero_add]
    exact hs
  obtain ⟨hO7,hL7,hQ₀,hQ₁,hC7,hO10,hL10,hP10,hCut,hC10⟩ :=
    near_aux_grade g hT hV hW hP hL hO hx hy'
  let C' := tenCut V W (shiftPair x y*V)
  let Q' := x^2*nearZ0 T V W+x*y*nearZ1 V W
  have hy2 : y^2=0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · change (0:PencilSource)*0=0
      rw [zero_mul]
    change (0:PencilSource)*(u.r/z.t)+(u.r/z.t)*0=0
    ring
  obtain ⟨hD₇,hE₇,hD₁₀,hE₁₀⟩ := near_weight_forms v x y (nearZ0 T V W) (nearZ1 V W)
    U R S (tenJ W P L) e C' M rfl rfl (hF.s.trans_lt hF.small) hF.product hQ₀.2 hQ₁.2
    hU hR hS hj' (hP 11).2 hCut.2
  let Z₇ := 6*e-2*tenJ W P L
  let D₇ := -3*U-8*S+Q'
  let E₇ := -2*R
  let D₁₀ := -9*R-32*x*y
  let E₁₀ := -8*tenJ W P L+16*e-6*U+2*C'
  have hz7 : sevenO V W (Y%ₘdFactor T W w.t w.c (w.t*x) (w.t*y))=0 := by
    rw [hs₀,hr₀]
    have h : (secRsub Y w).coeff 7=0 := congrFun secondOriginalDual_rows_zero (7:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,(secC_center hy w).prev (by decide),
      mul_zero,sub_zero] at h
    change sevenO V W (secR Y w)=0
    rw [sevenO,h,second_actual_low_vanish 9 (Or.inl rfl),
      second_actual_low_vanish 10 (Or.inr (Or.inl rfl))]
    ring
  have hz10 : tenCut V W (Y%ₘdFactor T W w.t w.c (w.t*x) (w.t*y))=0 := by
    rw [hs₀,hr₀]
    exact second_cut_ten_zero
  have h7 := corrected_near_seven hy htT.cent htT.L7 htT.P10 h₉ w.t w.c x y
  have h10 := corrected_near_ten hy htT.cent htT.L7 htT.P10 h₉ w.t w.c x y
  dsimp only at h7 h10
  rw [hz7,near_quad _ _ _ _ _ hy2] at h7
  rw [hz10] at h10
  have h7' : 0=w.t^2*(Z₇+D₇)+w.c*w.t*E₇+w.c*nearC7 V W P+sevenO V W O+
      w.t*sevenLin T V W P x y+w.t^2*0 := by
    unfold Z₇ D₇ E₇ U R S Q' A' B' nearC7 tenJ
    linear_combination h7
  have h10' : 0=w.t^3*(tenTop V W+D₁₀)+w.c*w.t*E₁₀+w.c*(-tenCut V W P)+tenCut V W O+
      w.t*tenCut V W (lowOne T V W P x y)+w.t^2*tenCut V W (lowTwo T V W P L x y) := by
    unfold D₁₀ E₁₀ U R C' A' B'
    unfold tenA tenB at h10
    linear_combination h10
  have hr7 := near_weight_scalar _ _ _ _ _ _ _ _ _ 2 ht' hc' h7'
  have hr10 := near_weight_scalar _ _ _ _ _ _ _ _ _ 3 ht' hc' h10'
  have hneg : v (-tenCut V W P).snd≤M := by rw [TrivSqZeroExt.snd_neg,v.map_neg];exact hC10.2
  have hzero : v (0:DualNumber PencilSource).snd<M := by rw [TrivSqZeroExt.snd_zero,map_zero];exact hm
  have hZ7 : v Z₇.snd<M := near_weight v z.t z.c _ _ _ _ _ _ _ 2 M (by decide) ht hc hm
    hD₇ hE₇.le hC7.2 hO7.2 hL7.2 hzero.le (fun _ => ⟨hE₇,hzero⟩) hr7
  have hZ10 : v (tenTop V W).snd<M := near_weight v z.t z.c _ _ _ _ _ _ _ 3 M (by decide) ht hc hm
    hD₁₀ hE₁₀ hneg hO10.2 hL10.2 hP10.2 (by intro h;contradiction) hr10
  refine ⟨hab,?_,?_⟩
  · have h₁ : v (3*(tenTop V W).snd)<M := by rw [map_mul,h3,one_mul];exact hZ10
    have h₂ : v (192*actualSecondShiftedA*secondFiniteShiftedB)<M := by
      rw [mul_assoc,map_mul,show v 192=1 from secondAdic_nat_unit q 192 (by decide),one_mul]
      exact hab
    have hh := v.map_add_lt h₁ h₂
    rw [hz,sub_add_cancel,map_mul,h8,one_mul,map_mul,(second_intermediate_units q).1,mul_one] at hh
    exact hh
  have h : Z₇.snd=2*(z.x*secondFiniteActualH.snd)-4*secondFiniteActualH1.snd := by
    change 6*e.snd+0*e.fst-(2*(tenJ W P L).snd+0*(tenJ W P L).fst)=_
    rw [hJ',hξ]
    ring
  rw [h] at hZ7
  exact hZ7

#print axioms second_near_mixed

end
end MultiplicationBudget.BReflection.Semilinear



