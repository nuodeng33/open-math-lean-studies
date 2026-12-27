import SecondPoleLinkFarIntercept
import SecondPoleLinkSourceRank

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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


def squareMixedIntercept :=
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  farCoeff (vOf Y T) (wOf Y T) secondPureIntercept

structure SecondSquareGenerated (S : Subring PencilSource) : Prop where
  a : Marked S trueParam secondOriginalEvenRow.a
  b : secondOriginalOddRow.b∈S
  d : secondOriginalEvenRow.d∈S
  f : Marked S trueParam secondOriginalEvenRow.f
  g : secondOriginalOddRow.g∈S
  j : Marked S trueParam secondFiniteActualH1.snd
  k : Marked S trueParam secondFiniteActualH0.snd
  e : Marked S trueParam (secondOriginalEvenRow.x*secondFiniteActualH.snd)
  c : Marked S trueParam (secondPureIntercept.coeff 6).fst
  r : (secondPureIntercept.coeff 5).snd∈S
  m : Marked S trueParam squareMixedIntercept.snd
  n : secondTrueY 27∈S

theorem second_square_generate (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2=secondV q secondOriginalEvenRow.c)
    (K : IntermediateField ℚ (secondK q)) :
    let S := secondGenerated q K
    let z := secondOriginalEvenRow
    Marked S trueParam actualSecondShiftedA →
    secondFiniteShiftedB∈S → z.d∈S → z.t^2/z.c∈S → z.u∈S →
    secondTrueY 30∈S → secondTrueY 29∈S → SecondSquareGenerated S := by
  let S := secondGenerated q K
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let δ := z.t^2/z.c
  let H := secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  dsimp only
  intro ha hb hd' hδ hu h30 h29
  obtain ⟨hA,hB,_,_,hf,hH,hx,hK,hN⟩ := second_far_square q hq A B F hd ht hc
  obtain ⟨_,hr₆,hr₅,hr₃⟩ := second_far_intercepts q A B F hd hx hf hH
  have hj := (second_far_rows q A B F hd ht hc.le).1
  have hη := F.eta
  have h8 := F.eighth
  have h9 := F.ninth
  rw [hA] at h8 hr₆
  rw [hB] at h9 hr₅
  rw [hA,hB,mul_one] at hη hj hK hN hr₃
  have hp : 0<v trueParam := F.pos.trans_eq hA
  have ht0 := (_root_.map_ne_zero v).mp hp.ne'
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h6 : v (6:PencilSource)=1 := secondAdic_nat_unit q 6 (by decide)
  have num (n : ℕ) : (n:PencilSource)∈S := natCast_mem S n
  have hthird : (1/3:PencilSource)∈S := by
    have h := secondGenerated_rat q K (1/3)
    rwa [map_div₀,map_one,map_ofNat] at h
  have hsixth : (1/6:PencilSource)∈S := by
    have h := secondGenerated_rat q K (1/6)
    rwa [map_div₀,map_one,map_ofNat] at h
  have heighth : (1/8:PencilSource)∈S := by
    have h := secondGenerated_rat q K (1/8)
    rwa [map_div₀,map_one,map_ofNat] at h
  have y : Marked S trueParam (secondOriginalTargetLabels 30) := by
    change secondOriginalTargetLabels 30/trueParam∈S
    rw [secondOriginalTargetLabels,scale,show dst₂ (30:Fin 31)%2=1 by decide,pow_one,
      mul_div_cancel_right₀ _ ht0]
    exact h30
  have w : secondOriginalTargetLabels 29∈S := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
    exact h29
  have ha₀ : Marked S trueParam z.a := by
    have h := Marked.add ha (Marked.mul_left (secondGenerated_rat q K (3/8)) y)
    rw [actualSecondShiftedA,sub_add_cancel] at h
    exact h
  have hb₀ : u.b∈S := by
    have h := S.add_mem hb (S.mul_mem (secondGenerated_rat q K (3/8)) w)
    rw [secondFiniteShiftedB,sub_add_cancel] at h
    exact h
  have hF : Marked S trueParam z.f := by
    refine secondGenerated_marked q K (-4*δ*a) z.f
      (Marked.mul_left (S.mul_mem (S.neg_mem (num 4)) hδ) ha) ?_
    rw [show 8*δ*a+2*z.f=2*(z.f- -4*δ*a) by ring,map_mul,h2,one_mul] at h8
    exact h8
  have hG : u.g∈S := by
    refine secondGenerated_near q K (-4*δ*b) u.g
      (S.mul_mem (S.mul_mem (S.neg_mem (num 4)) hδ) hb) ?_
    rw [show 8*δ*b+2*u.g=2*(u.g- -4*δ*b) by ring,map_mul,h2,one_mul] at h9
    exact h9
  have hN' : Marked S trueParam (trueParam*secondN) := secondGenerated_marked q K
    (264*a*b) _ (Marked.mul_right (Marked.mul_left (num 264) ha) hb) hN
  have hH' : Marked S trueParam H := by
    rw [show H=120*a*b+trueParam*secondN from second_normal_top]
    exact Marked.add (Marked.mul_right (Marked.mul_left (num 120) ha) hb) hN'
  have hJ : Marked S trueParam J := by
    refine secondGenerated_marked q K (1/6*(δ*H)) _
      (Marked.mul_left hsixth (Marked.mul_left hδ hH')) ?_
    rw [show δ*H-6*J= -6*(J-1/6*(δ*H)) by ring,map_mul,v.map_neg,h6,one_mul] at hj
    exact hj
  have eta : Marked S trueParam (z.x*H) := by
    apply secondGenerated_small q K
    rw [map_div₀]
    exact (div_lt_one₀ hp).mpr hη
  have omega' : Marked S trueParam secondFiniteActualH0.snd := by
    apply secondGenerated_small q K
    rw [map_div₀]
    exact (div_lt_one₀ hp).mpr hK
  refine ⟨ha₀,hb₀,hd',hF,hG,hJ,omega',eta,?_,?_,?_,?_⟩
  · refine secondGenerated_marked q K (-(z.f*z.u)) _
      (Marked.neg (Marked.mul_right hF hu)) ?_
    rw [sub_neg_eq_add];exact hr₆
  · refine secondGenerated_near q K (-(u.g*z.u)) _ (S.neg_mem (S.mul_mem hG hu)) ?_
    rw [sub_neg_eq_add];exact hr₅
  · let D := (24*J+72*(a*u.g+b*z.f)-12*(z.x*H))*z.u
    have hD : Marked S trueParam D := by
      unfold D
      rw [sub_eq_add_neg]
      exact Marked.mul_right (Marked.add (Marked.add (Marked.mul_left (num 24) hJ)
        (Marked.mul_left (num 72) (Marked.add (Marked.mul_right ha hG) (Marked.mul_left hb hF))))
        (Marked.neg (Marked.mul_left (num 12) eta))) hu
    refine secondGenerated_marked q K (-(1/3*D)) _
      (Marked.neg (Marked.mul_left hthird hD)) ?_
    change v (3*squareMixedIntercept.snd+D)<v trueParam at hr₃
    rw [show 3*squareMixedIntercept.snd+D=3*(squareMixedIntercept.snd- -(1/3*D)) by ring,
      map_mul,h3,one_mul] at hr₃
    exact hr₃
  have hN₀ : secondN∈S := by
    change trueParam*secondN/trueParam∈S at hN'
    rwa [mul_div_cancel_left₀ _ ht0] at hN'
  have hy₀ := S.add_mem hN₀ (S.mul_mem (S.mul_mem (S.mul_mem (show (7:PencilSource)∈S from num 7) h30) h29) heighth)
  rw [secondN,show 7*secondTrueY 30*secondTrueY 29*(1/8)=7*secondTrueY 30*secondTrueY 29/8 by ring,
    sub_add_cancel] at hy₀
  exact hy₀

#print axioms squareMixedIntercept
#print axioms SecondSquareGenerated
#print axioms second_square_generate


end
end MultiplicationBudget.BReflection.Semilinear

