import SecondPoleLinkDeepProportional
import SecondPoleLinkSquareRecover
import SecondPoleLinkLostHigh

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


theorem second_deep_retained (q : SecondActualPrime)
    (A B : PencilSource) (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hx : secondV q secondOriginalEvenRow.x≤
      secondV q (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c))
    (hA : secondV q A=secondV q trueParam)
    (hB : secondV q B=1) : False := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  have hp := F.pos.trans_eq hA
  have ht0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨hf,hg,_,_,hK,hJ⟩ := second_far_deep q A B F hd ht hc
  obtain ⟨r,hr,h6,h5,h3⟩ := second_deep_proportion q A B F hd ht hc hx
  have hη := F.eta
  rw [hA,hB,mul_one] at hK hJ hη h3
  rw [hA] at hf h6
  rw [hB] at hg h5
  have ha : v (a/trueParam)≤1 := by
    rw [map_div₀];exact (div_le_one₀ hp).mpr (F.alpha.trans hA.le)
  refine second_source_rank q (a/trueParam) b z.d r (secondTrueY 27) ha
    (F.beta.trans hB.le) hd hr (secondAdic_trueLabels_unit q 27).le ?_
  intro K
  dsimp only
  intro ha' hb' hd' hr' hn known
  let S := secondGenerated q K
  have num (n : ℕ) : (n:PencilSource)∈S := natCast_mem S n
  have mark (x : PencilSource) (h : v x<v trueParam) : Marked S trueParam x := by
    apply secondGenerated_small q K
    rw [map_div₀];exact (div_lt_one₀ hp).mpr h
  have hα : Marked S trueParam a := ha'
  have h30 := known 30 (by unfold squareKnown;decide)
  have h29 := known 29 (by unfold squareKnown;decide)
  have y : Marked S trueParam (secondOriginalTargetLabels 30) := by
    change secondOriginalTargetLabels 30/trueParam∈S
    rw [secondOriginalTargetLabels,scale,show dst₂ (30:Fin 31)%2=1 by decide,pow_one,
      mul_div_cancel_right₀ _ ht0]
    exact h30
  have w : secondOriginalTargetLabels 29∈S := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
    exact h29
  have ha₀ : Marked S trueParam z.a := by
    have h := Marked.add hα (Marked.mul_left (secondGenerated_rat q K (3/8)) y)
    change Marked S trueParam (actualSecondShiftedA+
      algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 30) at h
    rw [actualSecondShiftedA,sub_add_cancel] at h
    exact h
  have hb₀ : u.b∈S := by
    have h := S.add_mem hb' (S.mul_mem (secondGenerated_rat q K (3/8)) w)
    change secondFiniteShiftedB+algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 29∈S at h
    rw [secondFiniteShiftedB,sub_add_cancel] at h
    exact h
  have heighth : (1/8:PencilSource)∈S := by
    have h := secondGenerated_rat q K (1/8)
    rwa [map_div₀,map_one,map_ofNat] at h
  have hN : secondN∈S := by
    rw [secondN,show 7*secondTrueY 30*secondTrueY 29/8=7*secondTrueY 30*secondTrueY 29*(1/8) by ring]
    exact S.sub_mem hn (S.mul_mem (S.mul_mem (S.mul_mem (show (7:PencilSource)∈S from num 7) h30) h29) heighth)
  have hzn : Marked S trueParam (trueParam*secondN) := by
    rw [Marked,mul_div_cancel_left₀ _ ht0]
    exact hN
  have hTop : Marked S trueParam deepTop := by
    rw [deepTop,sub_eq_add_neg]
    exact Marked.add (Marked.mul_left (num 8) hzn)
      (Marked.neg (Marked.mul_right (Marked.mul_left (num 192) hα) hb'))
  refine second_square_recover q A B F.bounds hd K ?_ known
  exact ⟨ha₀,hb₀,hd',mark z.f hf,secondGenerated_small q K u.g hg,
    mark _ hJ,mark _ hK,mark _ hη,
    secondGenerated_marked q K (r*(-8*a)) _ (Marked.mul_left hr'
      (Marked.mul_left (S.neg_mem (num 8)) hα)) h6,
    secondGenerated_near q K (r*(-8*b)) _ (S.mul_mem hr' (S.mul_mem (S.neg_mem (num 8)) hb')) h5,
    second_mark_cancel q K 3 (by decide) _ (secondGenerated_marked q K (r*deepTop) _
      (Marked.mul_left hr' hTop) h3),hn⟩

#print axioms second_deep_retained




theorem second_deep_scales (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let δ := z.t^2/z.c
    let M := v A*v B
    (v secondFiniteActualH.snd<M ∧ v A=v trueParam ∧ v B=1 ∧ v δ<v z.x) ∨
    (v secondFiniteActualH.snd=M ∧ v z.x≤v δ ∧
      ((v trueParam<v A ∧ v B=1) ∨ (v A=v trueParam ∧ 1<v B))) := by
  let z := secondOriginalEvenRow
  let v := secondV q
  let δ := z.t^2/z.c
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let H := secondFiniteActualH.snd
  have h₁ : v (120*a*b)≤M := by
    rw [mul_assoc,map_mul,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul,map_mul]
    exact mul_le_mul F.alpha F.beta zero_le zero_le
  have hn : v (trueParam*secondN)≤M := by
    rw [map_mul,(second_intermediate_units q).1,mul_one]
    exact F.param.trans (le_mul_of_one_le_right zero_le F.big)
  have hH : v H≤M := by rw [show H=120*a*b+trueParam*secondN from second_normal_top];exact v.map_add_le h₁ hn
  rcases hH.lt_or_eq with h|h
  · have hab := second_far_nonzero q hq A B F hd ht hc.le h
    have hp : v (120*a*b)=M := by
      rw [mul_assoc,map_mul,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul]
      exact hab
    have hz : v trueParam=M := by
      have hh : v (-(120*a*b))=M := by rw [v.map_neg,hp]
      have h' := v.map_add_eq_of_lt_left (h.trans_eq hh.symm)
      rw [show -(120*a*b)+H=trueParam*secondN by unfold H a b;rw [second_normal_top];ring,
        hh,map_mul,(second_intermediate_units q).1,mul_one] at h'
      exact h'
    have hb : v B=1 := (F.big.eq_or_lt.resolve_right (fun he =>
      (F.param.trans_lt (lt_mul_of_one_lt_right F.pos he)).ne hz)).symm
    have ha : v A=v trueParam := by rw [hz];unfold M;rw [hb,mul_one]
    exact Or.inl ⟨h,ha,hb,lt_of_not_ge fun hx => second_deep_retained q A B F hd ht hc hx ha hb⟩
  have hx := (second_deep_x q A B F hd ht hc h).le
  refine Or.inr ⟨h,hx,?_⟩
  rcases F.param.lt_or_eq with hA|hA
  · rcases F.big.eq_or_lt with hB|hB
    · exact Or.inl ⟨hA,hB.symm⟩
    have hδ : v δ≤1 := by
      rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
      exact (div_le_one₀ ((pow_pos (zero_lt_one.trans ht) 2).trans hc)).mpr hc.le
    obtain ⟨hα,hβ⟩ := second_far_forced q A B F hδ
    have ha := F.alpha.eq_or_lt.resolve_right (fun h' => hA.ne (hα h').symm)
    have hb := F.beta.eq_or_lt.resolve_right (fun h' => hB.ne (hβ h').symm)
    obtain ⟨hf,_,_,_,hK,hJ⟩ := second_far_deep q A B F hd ht hc
    have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
    have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
    have hL := second_lost_high_exclusion q A B hA0 hB0 F.small hA hB F.a F.b hd F.f F.g hK
    exact (hf.ne (hL.2 ha hb hJ).1).elim
  rcases F.big.eq_or_lt with hB|hB
  · exact (second_deep_retained q A B F hd ht hc hx hA.symm hB.symm).elim
  exact Or.inr ⟨hA.symm,hB⟩

#print axioms second_deep_scales


end
end MultiplicationBudget.BReflection.Semilinear
