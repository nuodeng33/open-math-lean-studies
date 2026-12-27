import SecondPoleLinkTenLabels
import SecondPoleLinkFourSix
import SecondPoleLinkSharp
import SecondOriginalGap

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 4400000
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

/-- In the original dual ring there is just one copy of the four top
labels, independent of the sizes of t and c. -/
theorem second_dual_heads :
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    let a := 2*W.coeff 2-V.coeff 6
    let b := 2*W.coeff 1-V.coeff 5
    (W.coeff 2).snd=0 → (W.coeff 1).fst=0 → (V.coeff 6).snd=0 → (V.coeff 5).fst=0 →
    a.fst=8*actualSecondShiftedA ∧ b.snd=8*secondFiniteShiftedB ∧ a.snd=0 ∧ b.fst=0 ∧
    secondOriginalEvenRow.x*secondFiniteActualH.snd=3*(P.coeff 11).snd ∧
    (tenJ W P L).snd=2*secondFiniteActualH1.snd ∧
    (P.coeff 7-P.coeff 11*V.coeff 4)=secondFiniteActualH0 ∧
    (∀ k : Fin 31, Y.coeff k.val=secondDualTargetLabels secondOriginalTargetLabels k) ∧
    (top30 V W).fst=secondOriginalTargetLabels 30 ∧ (top30 V W).snd=0 ∧
    (top29 V W).fst=0 ∧ (top29 V W).snd=secondOriginalTargetLabels 29 ∧
    3*(tenTop V W).snd=8*(trueParam*secondN)-192*actualSecondShiftedA*secondFiniteShiftedB := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  dsimp only
  intro hw2 hw1 hv6 hv5
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have htT : SectionOK Y w T := sectionT_ok hy _
  let e := P.coeff 11
  let J := 2*L.coeff 3+e-2*W.coeff 1*w.f-2*W.coeff 2*w.g
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  have hf₀ : L.coeff 6=w.f := htT.L6
  have hg₀ : L.coeff 5=w.g := htT.L5
  have htJ : tenJ W P L=J := by rw [tenJ,hf₀,hg₀]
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
    have hw0 : (W.coeff 2).snd=0 := hw2
    have hv0 : (V.coeff 6).snd=0 := hv6
    change 2*(W.coeff 2).snd+0*(W.coeff 2).fst-(V.coeff 6).snd=0
    rw [hw0,hv0]
    ring
  have hB₀ : B'.fst=0 := by
    have hw0 : (W.coeff 1).fst=0 := hw1
    have hv0 : (V.coeff 5).fst=0 := hv5
    change 2*(W.coeff 1).fst-(V.coeff 5).fst=0
    rw [hw0,hv0]
    ring
  have hH : 3*hOf Y Z=secondFiniteActualH :=
    (actual_second_H_constant hy {w with x:=0}).2.2.2.2
  have hξ : z.x*secondFiniteActualH.snd=3*e.snd := by
    have h' : w.x*secondFiniteActualH=3*e := by rw [he,←hH];ring
    have hh' := congrArg TrivSqZeroExt.snd h'
    change z.x*secondFiniteActualH.snd+w.x.snd*secondFiniteActualH.fst=
      3*e.snd+0*e.fst at hh'
    rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,zero_mul,zero_mul,add_zero,add_zero] at hh'
    exact hh'
  have htop30 : top30 V W=Y.coeff 30 := by
    obtain ⟨v6,_,w2,_,_⟩ := actual_second_H_constant hy w
    change V.coeff 6=Y.coeff 30-2*w.a at v6
    change W.coeff 2=3*w.a-Y.coeff 30 at w2
    rw [top30,v6,w2]
    ring
  have htop29 : top29 V W=Y.coeff 29 := by
    obtain ⟨_,v5,_,w1,_⟩ := actual_second_H_constant hy w
    change V.coeff 5=Y.coeff 29-2*w.b at v5
    change W.coeff 1=3*w.b-Y.coeff 29 at w1
    rw [top29,v5,w1]
    ring
  have h27 : Y.coeff 27=(⟨0,secondOriginalTargetLabels 27⟩:DualNumber PencilSource) := hslot 27
  have h30a : (top30 V W).fst=secondOriginalTargetLabels 30 := by rw [htop30,h30];rfl
  have h30b : (top30 V W).snd=0 := by rw [htop30,h30];rfl
  have h29a : (top29 V W).fst=0 := by rw [htop29,h29];rfl
  have h29b : (top29 V W).snd=secondOriginalTargetLabels 29 := by rw [htop29,h29];rfl
  have h27b : (Y.coeff 27).snd=secondOriginalTargetLabels 27 := by rw [h27];rfl
  have hJ' : (tenJ W P L).snd=2*secondFiniteActualH1.snd := by
    rw [htJ,hJ]
    change 2*secondFiniteActualH1.snd+0*secondFiniteActualH1.fst=2*secondFiniteActualH1.snd
    rw [zero_mul,add_zero]
  have h₇ : P.coeff 7-e*V.coeff 4=secondFiniteActualH0 := by
    change P.coeff 7=secondFiniteActualH0+w.x*hOf Y Z*(vOf Y Z).coeff 4 at h7
    rw [h7,he,hv,add_sub_cancel_right]
  refine ⟨hA',hB',hA₀,hB₀,hξ,hJ',h₇,hslot,h30a,h30b,h29a,h29b,?_⟩
  have hZ := ten_top_scalar A' B' (Y.coeff 27) (top30 V W) (top29 V W) (tenTop V W)
    hA₀ hB₀ h30b h29a (ten_readout hy htT.cent htT.L7).1
  rw [hA',hB',h27b,h30a,h29b,second_ten_labels.1] at hZ
  change 3*(tenTop V W).snd=8*(trueParam*secondN)-192*actualSecondShiftedA*secondFiniteShiftedB
  linear_combination hZ

#print axioms second_dual_heads

end
end MultiplicationBudget.BReflection.Semilinear

