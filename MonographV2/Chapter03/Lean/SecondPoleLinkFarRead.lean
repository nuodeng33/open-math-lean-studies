import SecondPoleLinkFarHeads
import SecondPoleLinkFarFrame
import SecondPoleLinkDualHeads
import SecondPoleLinkNearWeight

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


theorem second_far_readout (q : SecondActualPrime) (A B : PencilSource) (hF : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let M := v A*v B
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let C := (tenCut (vOf Y T) (wOf Y T) (pOf Y T)).snd
    let U := actualSecondShiftedA*u.g+secondFiniteShiftedB*z.f
    ∃ O L Q D Z e E : PencilSource, v O≤M ∧ v L≤M ∧ v Q≤M ∧ v C≤M ∧
      v (z.t*D)≤M ∧ v (z.c/z.t^2*(z.t*E))≤M ∧
      z.x*secondFiniteActualH.snd=3*e ∧
      3*Z=8*(trueParam*secondN)-192*actualSecondShiftedA*secondFiniteShiftedB ∧
      0=z.t^3*(Z+D)+z.c*z.t*((-16*secondFiniteActualH1.snd-48*U)+(16*e+2*E))+
        z.c*(-C)+O+z.t*L+z.t^2*Q := by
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
  have hs : v (z.s/z.t)<v A := by
    rw [map_div₀,div_lt_iff₀ (zero_lt_one.trans ht)]
    exact hF.s.trans_lt (lt_mul_of_one_lt_right hF.pos ht)
  have hr : v (u.r/z.t)<v B := by
    rw [map_div₀,div_lt_iff₀ (zero_lt_one.trans ht)]
    exact hF.r.trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans_le hF.big) ht)
  have hx : g.pure 2 x := ⟨rfl,hs.le⟩
  have hy' : g.pure 1 y := ⟨rfl,hr.le⟩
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
  obtain ⟨hA',hB',hA₀,hB₀,hξ,hJ',_,_,_,_,_,_,hz⟩ := second_dual_heads
    (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  change A'.fst=8*actualSecondShiftedA at hA'
  change B'.snd=8*secondFiniteShiftedB at hB'
  change A'.snd=0 at hA₀
  change B'.fst=0 at hB₀
  change z.x*secondFiniteActualH.snd=3*e.snd at hξ
  change (tenJ W P L).snd=2*secondFiniteActualH1.snd at hJ'
  change 3*(tenTop V W).snd=8*(trueParam*secondN)-192*actualSecondShiftedA*secondFiniteShiftedB at hz
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  let M := v A*v B
  let U := A'*L.coeff 5+B'*L.coeff 6
  let R := A'*y+B'*x
  have hU : U.snd=8*(actualSecondShiftedA*u.g+secondFiniteShiftedB*z.f) := by
    rw [show U=A'*L.coeff 5+B'*L.coeff 6 from rfl,hf₀,hg₀]
    change A'.fst*u.g+A'.snd*w.g.fst+(B'.fst*w.f.snd+B'.snd*z.f)=_
    rw [hA',hB',hA₀,hB₀]
    ring
  have hR : v (z.t*R.snd)≤M := by
    have h' : z.t*R.snd=8*(actualSecondShiftedA*u.r+secondFiniteShiftedB*z.s) := by
      change z.t*(A'.fst*(u.r/z.t)+A'.snd*0+(B'.fst*0+B'.snd*(z.s/z.t)))=_
      rw [hA',hB']
      field_simp
      ring
    rw [h',map_mul,h8,one_mul]
    apply v.map_add_le
    · rw [map_mul];exact mul_le_mul hF.alpha hF.r zero_le zero_le
    rw [map_mul,mul_comm];exact mul_le_mul hF.s hF.beta zero_le zero_le
  obtain ⟨_,_,_,_,_,hO10,hL10,hP10,_,hC10⟩ := near_aux_grade g hT hV hW hP hL hO hx hy'
  let C' := tenCut V W (shiftPair x y*V)
  let σ := z.c/z.t^2
  let m : DualNumber PencilSource := ⟨σ,0⟩
  have hS : g.pure 2 (m*w.s) := by
    constructor
    · change σ*w.s.snd+0*w.s.fst=0
      rw [hs',mul_zero,zero_mul,zero_add]
    exact hF.scaledS
  have hR' : g.pure 1 (m*w.r) := by
    constructor
    · change σ*w.r.fst=0
      rw [hr',mul_zero]
    change v (σ*u.r+0*w.r.fst)≤v B
    rw [zero_mul,add_zero];exact hF.scaledR
  have hCut := (near_aux_grade g hT hV hW hP hL hO hS hR').2.2.2.2.2.2.2.2.1
  have hC : v (σ*(z.t*C'.snd))≤M := by
    have hc' : tenCut V W (shiftPair (m*w.s) (m*w.r)*V)=m*(w.t*C') := by
      unfold C' tenCut
      rw [←hs₀,←hr₀,cut_scaled_pair,cut_scaled_pair,cut_scaled_pair,
        cut_scaled_pair,cut_scaled_pair,cut_scaled_pair]
      ring
    have h : v (tenCut V W (shiftPair (m*w.s) (m*w.r)*V)).snd≤M := hCut.2
    rw [hc'] at h
    change v (σ*(z.t*C'.snd+w.t.snd*C'.fst)+0*(w.t*C').fst)≤M at h
    rwa [ht',zero_mul,add_zero,zero_mul,add_zero] at h
  have hxy : v (z.t*(x.fst*y.snd))≤M := by
    rw [←mul_assoc,show z.t*x.fst=z.s by change z.t*(z.s/z.t)=z.s;field_simp,map_mul]
    exact mul_le_mul hF.s hr.le zero_le zero_le
  let D₁₀ := -9*R-32*x*y
  let E₁₀ := -8*tenJ W P L+16*e-6*U+2*C'
  have hD : v (z.t*D₁₀.snd)≤M := by
    have h : D₁₀.snd= -(9*R.snd)-32*(x.fst*y.snd) := by
      change -9*R.snd+(-0)*R.fst-(32*x.fst*y.snd+(32*x.snd+0*x.fst)*0)=_
      ring
    rw [h,mul_sub,mul_neg,mul_left_comm z.t 9,mul_left_comm z.t 32]
    apply v.map_sub_le
    · rw [v.map_neg,map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 9)).trans hR
    rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 32)).trans hxy
  let W' := actualSecondShiftedA*u.g+secondFiniteShiftedB*z.f
  have hE : E₁₀.snd=(-16*secondFiniteActualH1.snd-48*W')+(16*e.snd+2*C'.snd) := by
    change -8*(tenJ W P L).snd+(-0)*(tenJ W P L).fst+(16*e.snd+0*e.fst)-
      (6*U.snd+0*U.fst)+(2*C'.snd+0*C'.fst)=_
    rw [hJ',hU]
    unfold W'
    ring
  have hz10 : tenCut V W (Y%ₘdFactor T W w.t w.c (w.t*x) (w.t*y))=0 := by
    rw [hs₀,hr₀]
    exact second_cut_ten_zero
  have h10 := corrected_near_ten hy htT.cent htT.L7 htT.P10 h₉ w.t w.c x y
  dsimp only at h10
  rw [hz10] at h10
  have h10' : 0=w.t^3*(tenTop V W+D₁₀)+w.c*w.t*E₁₀+w.c*(-tenCut V W P)+tenCut V W O+
      w.t*tenCut V W (lowOne T V W P x y)+w.t^2*tenCut V W (lowTwo T V W P L x y) := by
    unfold D₁₀ E₁₀ U R C' A' B'
    unfold tenA tenB at h10
    linear_combination h10
  have hr10 := near_weight_scalar _ _ _ _ _ _ _ _ _ 3 ht' hc' h10'
  rw [hE,TrivSqZeroExt.snd_neg] at hr10
  exact ⟨_,_,_,_,_,_,_,hO10.2,hL10.2,hP10.2,hC10.2,hD,hC,hξ,hz,hr10⟩

#print axioms second_far_readout

end
end MultiplicationBudget.BReflection.Semilinear

