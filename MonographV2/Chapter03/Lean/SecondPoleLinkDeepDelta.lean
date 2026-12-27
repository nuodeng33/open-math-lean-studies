import SecondPoleLinkDeepPure
import SecondPoleLinkSquareGenerated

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


/-- Error between the two literal polynomial cuts, before dividing by an
uncontrolled coefficient. The even cut is already exact. -/
theorem second_top_cut_delta (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (δ : PencilSource) (hη : secondV q (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤
      secondV q δ*(secondV q A*secondV q B)) :
    let v := secondV q
    let R := secondPureIntercept
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    (deepCut 6).fst=(R.coeff 6).fst ∧
    v ((deepCut 5).snd-(R.coeff 5).snd)≤v δ*v B ∧
    v ((tenCut (vOf Y T) (wOf Y T) (pOf Y T)).snd-squareMixedIntercept.snd)≤v δ*(v A*v B) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let R := secondPureIntercept
  let e := P.coeff 11
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy _
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨_,_,hV,hP,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b hd F.f F.g
  obtain ⟨_,_,_,_,hξ,_,_,_,h30,_,h29,_⟩ :=
    second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  have h₉ : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  have h3 := low_cut_intercept hy hT.cent hT.P10 h₉ 0
  have h5 := low_cut_intercept hy hT.cent hT.P10 h₉ 2
  have h6 := low_cut_intercept hy hT.cent hT.P10 h₉ 3
  change cut V P 3=R.coeff 3+e*(V.coeff 0-V.coeff 5*V.coeff 3) at h3
  change cut V P 5=R.coeff 5+e*(V.coeff 2-V.coeff 5*V.coeff 5) at h5
  change cut V P 6=R.coeff 6+e*(V.coeff 3-V.coeff 5*V.coeff 6) at h6
  have he0 : e.fst=0 := (hP 11).1
  have hV5 : (V.coeff 5).fst=0 := (hV 5).1
  have he : v e.snd≤v δ*(v A*v B) := by
    change z.x*secondFiniteActualH.snd=3*e.snd at hξ
    rwa [hξ,map_mul,show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul] at hη
  have hV2 : v (V.coeff 2).fst≤1 := (hV 2).2.trans F.small.le
  refine ⟨?_,?_,?_⟩
  · change (cut V P 6).fst=(R.coeff 6).fst
    rw [h6,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,he0,zero_mul,add_zero]
  · change v ((cut V P 5).snd-(R.coeff 5).snd)≤v δ*v B
    rw [h5,TrivSqZeroExt.snd_add,add_sub_cancel_left]
    change v (e.fst*(V.coeff 2-V.coeff 5*V.coeff 5).snd+
      e.snd*(V.coeff 2-V.coeff 5*V.coeff 5).fst)≤v δ*v B
    rw [he0,zero_mul,zero_add,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,hV5,zero_mul,sub_zero,map_mul]
    exact ((mul_le_of_le_one_right zero_le hV2).trans he).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le F.small.le) zero_le)
  let G := 8*(V.coeff 0-V.coeff 5*V.coeff 3)-
      top30 V W*(V.coeff 2-V.coeff 5*V.coeff 5)-top29 V W*(V.coeff 3-V.coeff 5*V.coeff 6)
  have hEq : tenCut V W P-squareMixedIntercept=e*G := by
    change tenCut V W P-farCoeff V W R=e*G
    rw [tenCut,farCoeff,h3,h5,h6]
    unfold G
    ring
  have hG : v G.fst≤1 := by
    change (top30 V W).fst=secondOriginalTargetLabels 30 at h30
    change (top29 V W).fst=0 at h29
    unfold G
    simp only [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,h30,h29,hV5,zero_mul,sub_zero]
    change v (8*(V.coeff 0).fst-secondOriginalTargetLabels 30*(V.coeff 2).fst)≤1
    apply v.map_sub_le
    · rw [map_mul,show v 8=1 from secondAdic_nat_unit q 8 (by decide),one_mul]
      exact (hV 0).2
    rw [map_mul,secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact (mul_le_of_le_one_left zero_le (secondAdic_trueParam_small q).le).trans hV2
  change v ((tenCut V W P).snd-squareMixedIntercept.snd)≤v δ*(v A*v B)
  rw [←TrivSqZeroExt.snd_sub,hEq]
  change v (e.fst*G.snd+e.snd*G.fst)≤v δ*(v A*v B)
  rw [he0,zero_mul,zero_add,map_mul]
  exact (mul_le_of_le_one_right zero_le hG).trans he

theorem second_deep_cut_delta (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let δ := z.t^2/z.c
    let R := secondPureIntercept
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    (deepCut 6).fst=(R.coeff 6).fst ∧
    v ((deepCut 5).snd-(R.coeff 5).snd)≤v δ*v B ∧
    v ((tenCut (vOf Y T) (wOf Y T) (pOf Y T)).snd-squareMixedIntercept.snd)≤v δ*(v A*v B) := by
  have h := second_deep_eta q A B F hd ht hc
  dsimp only at h
  rw [map_mul] at h
  exact second_top_cut_delta q A B F.bounds hd (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)
    ((le_mul_of_one_le_left zero_le ht.le).trans h.le)

#print axioms second_top_cut_delta
#print axioms second_deep_cut_delta


end
end MultiplicationBudget.BReflection.Semilinear



