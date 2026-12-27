import SecondPoleLinkCubicScalar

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

def secondPureIntercept :=
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  shiftR0 (Y/ₘT) (vOf Y T)

theorem second_cubic_read (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (μ M N : PencilSource)
    (hμ : secondV q μ<1) (hM : 0<secondV q M) (hN : 0<secondV q N)
    (hM' : secondV q M<1)
    (hμA : secondV q μ*secondV q A≤secondV q M) (hμB : secondV q μ*secondV q B≤secondV q N)
    (hα : secondV q actualSecondShiftedA≤secondV q M)
    (hβ : secondV q secondFiniteShiftedB≤secondV q N) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let x := z.x
    ∃ c₀ c₁ c₂ d₀ d₁ d₂ : PencilSource,
      c₀=(secondPureIntercept.coeff 6).fst ∧ d₀=(secondPureIntercept.coeff 5).snd ∧
      v c₀≤v A ∧ v c₁≤v A ∧ v c₂≤v A ∧ v μ*v (3*c₂-5*z.f+trueParam*Q secondTrueY false)<v M ∧
      v d₀≤v B ∧ v d₁≤v B ∧ v d₂≤v B ∧ v μ*v (3*d₂-5*u.g+Q secondTrueY true)<v N ∧
      c₀+x*c₁+x^2*c₂+x^3*(-8*a)+z.f*z.u-x*z.s=0 ∧
      d₀+x*d₁+x^2*d₂+x^3*(-8*b)+u.g*z.u-x*u.r=0 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let g := secondFiniteValGrade v (v A) (v B) hA
  let J := Y/ₘT
  let U := wbar V W
  let R₀ := shiftR0 J V
  let R₁ := shiftR1 J V U
  let R₂ := shiftR2 J V U
  let R₃ := shiftR3 J V U
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hT,_,hV,_,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  have hTarget : g.Good Y := secondFinite_target_grade q A B hA hParam hB
  obtain ⟨h₀,h₁,h₂⟩ := pure_reciprocal_pair g hy ht.cent hTarget hT hV hW
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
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
  have h28 : Y.coeff 28=(⟨secondOriginalTargetLabels 28,0⟩:DualNumber PencilSource) := hslot 28
  have h27 : Y.coeff 27=(⟨0,secondOriginalTargetLabels 27⟩:DualNumber PencilSource) := hslot 27
  have h26 : Y.coeff 26=(⟨secondOriginalTargetLabels 26,0⟩:DualNumber PencilSource) := hslot 26
  have h25 : Y.coeff 25=(⟨0,secondOriginalTargetLabels 25⟩:DualNumber PencilSource) := hslot 25
  have h30a : (top30 V W).fst=secondOriginalTargetLabels 30 := by rw [htop30,h30];rfl
  have h29a : (top29 V W).fst=0 := by rw [htop29,h29];rfl
  have h29b : (top29 V W).snd=secondOriginalTargetLabels 29 := by rw [htop29,h29];rfl
  have h27a : (Y.coeff 27).fst=0 := by rw [h27];rfl
  have h27b : (Y.coeff 27).snd=secondOriginalTargetLabels 27 := by rw [h27];rfl
  have h28a : (Y.coeff 28).fst=secondOriginalTargetLabels 28 := by rw [h28];rfl
  have h26a : (Y.coeff 26).fst=secondOriginalTargetLabels 26 := by rw [h26];rfl
  have h25b : (Y.coeff 25).snd=secondOriginalTargetLabels 25 := by rw [h25];rfl
  have h30' : v (top30 V W).fst=v trueParam := by
    rw [h30a,secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h27' : v (secondOriginalTargetLabels 27)≤1 := by
    rw [secondAdic_target_exact,show dst₂ (27:Fin 31)%2=1 by decide,pow_one]
    exact (secondAdic_trueParam_small q).le
  have hX : 2*(W.coeff 2).fst-(V.coeff 6).fst=8*actualSecondShiftedA := hA'
  have hY : 2*(W.coeff 1).snd-(V.coeff 5).snd=8*secondFiniteShiftedB := by
    change 2*(W.coeff 1).snd+0*(W.coeff 1).fst-(V.coeff 5).snd=_ at hB'
    rw [zero_mul,add_zero] at hB'
    exact hB'
  have htop' : 3*(V.coeff 6).fst+2*(W.coeff 2).fst=(top30 V W).fst := rfl
  obtain ⟨hVX,hWG⟩ := ten_lead_small v actualSecondShiftedA (top30 V W).fst
    (V.coeff 6).fst (W.coeff 2).fst (secondAdic_nat_unit q 4 (by decide))
    (secondAdic_nat_unit q 8 (by decide)) (hα.trans_lt hM') (h30'.trans_lt (secondAdic_trueParam_small q)) hX htop'

  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have ha' : v (2*(W.coeff 2).fst-(V.coeff 6).fst)≤v M := by
    rw [hX,map_mul,h8,one_mul]
    exact hα
  have hb' : v (2*(W.coeff 1).snd-(V.coeff 5).snd)≤v N := by
    rw [hY,map_mul,h8,one_mul]
    exact hβ
  obtain ⟨hsm,hsm'⟩ := cubic_linear_small v μ A B M N (V.coeff 6).fst (V.coeff 5).snd
    (V.coeff 4).fst (W.coeff 2).fst (W.coeff 1).snd (W.coeff 0).fst (secondOriginalTargetLabels 27)
    hμ hM hN hB hμA hμB (hV 6).2 hVX (hV 5).2 (hW 2).2 hWG (hW 1).2
    (hV 4).2 (hW 0).2 h27' ha' hb'
  obtain ⟨hc,hd'⟩ := reciprocal_two_coefficients hy ht.cent ht.L7
  obtain ⟨hc',hd''⟩ := cubic_scalar_formula (R₂.coeff 6) (R₂.coeff 5) (Y.coeff 26) (top30 V W)
    (Y.coeff 28) (top29 V W) (Y.coeff 25) (L.coeff 6) (L.coeff 5)
    (V.coeff 6) (V.coeff 5) (V.coeff 4) (W.coeff 2) (W.coeff 1) (W.coeff 0)
    (Y.coeff 27) (hV 5).1 (hW 1).1 h27a h29a hc hd'
  obtain ⟨_,hq₁,hq₂⟩ := second_ten_labels
  have h6 : L.coeff 6=w.f := ht.L6
  have h5 : L.coeff 5=w.g := ht.L5
  rw [h26a,h30a,h28a,hq₁,h6] at hc'
  rw [h25b,h29b,h28a,hq₂,h27b,h5] at hd''
  have hca : v μ*v (3*(R₂.coeff 6).fst-5*z.f+trueParam*Q secondTrueY false)<v M := by
    rw [←mul_add] at hc'
    have h := congrArg v hc'
    rw [map_mul,h8,one_mul,v.map_neg] at h
    change v μ*v (3*(R₂.coeff 6).fst-5*w.f.fst+trueParam*Q secondTrueY false)<v M
    rw [h]
    exact hsm
  have hcb : v μ*v (3*(R₂.coeff 5).snd-5*u.g+Q secondTrueY true)<v N := by
    rw [←mul_add] at hd''
    have h := congrArg v hd''
    rw [map_mul,h8,one_mul,v.map_neg] at h
    change v μ*v (3*(R₂.coeff 5).snd-5*w.g.snd+Q secondTrueY true)<v N
    rw [h]
    exact hsm'
  refine ⟨(R₀.coeff 6).fst,(R₁.coeff 6).fst,(R₂.coeff 6).fst,
    (R₀.coeff 5).snd,(R₁.coeff 5).snd,(R₂.coeff 5).snd,
    rfl,rfl,(h₀ 6).2,(h₁ 6).2,(h₂ 6).2,hca,(h₀ 5).2,(h₁ 5).2,(h₂ 5).2,hcb,?_⟩
  obtain ⟨hl6,hl5⟩ := pure_reciprocal_top hy ht.cent
  change R₃.coeff 6= -A' at hl6
  change R₃.coeff 5= -B' at hl5
  have he6 := pure_reciprocal_original hy w 6 (by decide)
  have he5 := pure_reciprocal_original hy w 5 (by decide)
  have hE1 : (secS Y w).coeff 6=0 := congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have hE2 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  change (secS Y w).coeff 6=R₀.coeff 6+w.x*R₁.coeff 6+w.x^2*R₂.coeff 6+w.x^3*R₃.coeff 6+
    w.f*w.u-w.x*w.s at he6
  change (secS Y w).coeff 5=R₀.coeff 5+w.x*R₁.coeff 5+w.x^2*R₂.coeff 5+w.x^3*R₃.coeff 5+
    w.g*w.u-w.x*w.r at he5
  rw [hE1,hl6] at he6
  rw [hE2,hl5] at he5
  have h1 := congrArg TrivSqZeroExt.fst he6
  have h2 := congrArg TrivSqZeroExt.snd he5
  obtain ⟨_,_,_,_,_,hx,_,hu,_⟩ := second_original_colors
  change w.x.snd=0 at hx
  change w.u.snd=0 at hu
  simp only [TrivSqZeroExt.fst_zero,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_neg,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow,hA'] at h1
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_neg,TrivSqZeroExt.fst_mul,
    show ∀ a b : DualNumber PencilSource, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    pow_succ,pow_zero,hx,hu,hB',one_mul,zero_mul,mul_zero,zero_add,add_zero] at h2
  constructor
  · rw [neg_mul]
    exact h1.symm
  simpa only [secondOriginalEvenRow,secondOriginalOddRow,pow_succ,pow_zero,one_mul,neg_mul]
    using h2.symm

#print axioms secondPureIntercept
#print axioms second_cubic_read

end
end MultiplicationBudget.BReflection.Semilinear

