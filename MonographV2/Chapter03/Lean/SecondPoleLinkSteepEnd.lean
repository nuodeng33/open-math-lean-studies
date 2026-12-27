import SecondPoleLinkSteepPrefix
import SecondPoleLinkSquareEnd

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


theorem second_steep_slots (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (K : IntermediateField ℚ (secondK q)) (G : SecondDeepGenerated (secondGenerated q K))
    (known : ∀ j : Fin 31, squareKnown j → secondTrueY j∈secondGenerated q K)
    (ht₀ : trueParam≠0) (hm : trueParam∈secondGenerated q K) :
    let S := secondGenerated q K
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    z.x∈S → Marked S trueParam z.s → u.r∈S →
    Marked S trueParam (z.f*z.u) → u.g*z.u∈S → Marked S trueParam (deepEntry*z.u) →
    Marked S trueParam (secondPureIntercept.coeff 6).fst ∧
      (secondPureIntercept.coeff 5).snd∈S ∧ Marked S trueParam (3*squareMixedIntercept.snd) := by
  let S := secondGenerated q K
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let g := sourceGrade S trueParam ht₀ hm
  let J := Y/ₘT
  let U := wbar V W
  let R₀ := shiftR0 J V
  let R₁ := shiftR1 J V U
  let R₂ := shiftR2 J V U
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hY,hT,hV,hW⟩ := second_steep_prefix q A B F hd K G known ht₀ hm
  obtain ⟨h₁,h₂,_⟩ := steep_reciprocal g hy ht.cent hY hT hV hW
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
  dsimp only
  intro hx hs hr hf hg hD
  obtain ⟨_,_,_,hf₀,hg₀,hx₀,_,hu₀,_,hs₀,hr₀⟩ := second_original_colors
  have hfu : g.pure 2 (w.f*w.u) := by
    refine ⟨?_,hf⟩
    change w.f.fst*w.u.snd+w.f.snd*w.u.fst=0
    rw [hf₀,hu₀,mul_zero,zero_mul,add_zero]
  have hgu : g.pure 1 (w.g*w.u) := by
    refine ⟨?_,?_⟩
    · rw [TrivSqZeroExt.fst_mul,hg₀,zero_mul]
    change w.g.fst*w.u.snd+w.g.snd*w.u.fst∈S
    rw [hg₀,zero_mul,zero_add]
    exact hg
  obtain ⟨hp,hw⟩ := steep_pure g hy w hY ⟨hx₀,hx⟩ ⟨hs₀,hs⟩ ⟨hr₀,hr⟩ hfu hgu h6 h5 hT hV hW
  refine ⟨hp.2,hw.2,?_⟩
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let H := secondFiniteActualH.snd
  let C₁ := (farCoeff V W R₁).snd
  let C₂' := (farCoeff V W R₂).snd
  have h₁' : Marked S trueParam C₁ := (farCoeff_good g hV hW h₁).2
  have h₂' : Marked S trueParam C₂' := (farCoeff_good g hV hW h₂).2
  have num (n : ℕ) : (n:PencilSource)∈S := natCast_mem S n
  have hC : Marked S trueParam (1920*a*b-8*H) := by
    rw [sub_eq_add_neg]
    exact Marked.add (Marked.mul_right (Marked.mul_left (num 1920) G.alpha) G.beta)
      (Marked.neg (Marked.mul_left (num 8) G.H))
  have hR : Marked S trueParam (-120*(a*u.r+b*z.s)) :=
    Marked.mul_left (S.neg_mem (num 120)) (Marked.add (Marked.mul_right G.alpha hr)
      (Marked.mul_left G.beta hs))
  change 3*squareMixedIntercept.snd+3*C₁*z.x+3*C₂'*z.x^2+(1920*a*b-8*H)*z.x^3+
    deepEntry*z.u-z.x*(-120*(a*u.r+b*z.s))=0 at h
  rw [show 3*squareMixedIntercept.snd=z.x*(-120*(a*u.r+b*z.s))+
    -(3*C₁*z.x+3*C₂'*z.x^2+(1920*a*b-8*H)*z.x^3+deepEntry*z.u) by linear_combination h]
  exact Marked.add (Marked.mul_left hx hR) (Marked.neg (Marked.add (Marked.add
    (Marked.add (Marked.mul_right (Marked.mul_left (num 3) h₁') hx)
      (Marked.mul_right (Marked.mul_left (num 3) h₂') (S.pow_mem hx 2)))
    (Marked.mul_right hC (S.pow_mem hx 3))) hD))

#print axioms second_steep_slots




theorem second_steep_impossible (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hl : 1<secondV q (secondOriginalEvenRow.t*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)))
    (hq : secondGood q) : False := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let δ := z.t^2/z.c
  let H := secondFiniteActualH.snd
  obtain ⟨hH,hA,hB,_⟩ := second_deep_retains q hq A B F hd ht hc
  obtain ⟨hx,hu,hf,hg,hD⟩ := second_steep_data q A B F hd ht hc hl hq
  obtain ⟨_,_,hs,hr,_⟩ := second_far_deep q A B F hd ht hc
  rw [hA] at hf hs
  rw [hB] at hg hr
  rw [hA,hB,mul_one] at hD
  have hp := F.pos.trans_eq hA
  have ht₀ := (_root_.map_ne_zero v).mp hp.ne'
  refine second_deep_rank q A B F hd ht hc hH hA hB z.x (δ*z.u) hx hu ?_
  intro K
  dsimp only
  intro hx' hu' G known
  let S := secondGenerated q K
  have hm : trueParam∈S := secondGenerated_small q K _ (secondAdic_trueParam_small q)
  have num (n : ℕ) : (n:PencilSource)∈S := natCast_mem S n
  refine second_steep_slots q A B F hd K G known ht₀ hm hx' ?_
    (secondGenerated_small q K _ hr) ?_ ?_ ?_
  · apply secondGenerated_small q K
    rw [map_div₀];exact (div_lt_one₀ hp).mpr hs
  · apply second_mark_cancel q K 2 (by decide)
    change Marked S trueParam (2*(z.f*z.u))
    refine secondGenerated_marked q K ((δ*z.u)*(-8*a)) _
      (Marked.mul_left hu' (Marked.mul_left (S.neg_mem (num 8)) G.alpha)) ?_
    rw [show 2*(z.f*z.u)-δ*z.u*(-8*a)=(2*z.f-δ*(-8*a))*z.u by ring]
    exact hf
  · have h₂ : (1/2:PencilSource)∈S := by
      have h := secondGenerated_rat q K (1/2)
      rwa [map_div₀,map_one,map_ofNat] at h
    have h₂' : 2*(u.g*z.u)∈S := by
      refine secondGenerated_near q K ((δ*z.u)*(-8*b)) _
        (S.mul_mem hu' (S.mul_mem (S.neg_mem (num 8)) G.beta)) ?_
      rw [show 2*(u.g*z.u)-δ*z.u*(-8*b)=(2*u.g-δ*(-8*b))*z.u by ring]
      exact hg
    have h := S.mul_mem h₂ h₂'
    rw [show 1/2*(2*(u.g*z.u))=u.g*z.u by ring] at h
    exact h
  have hk : Marked S trueParam (8*H-1152*a*b) := by
    rw [sub_eq_add_neg]
    exact Marked.add (Marked.mul_left (num 8) G.H)
      (Marked.neg (Marked.mul_right (Marked.mul_left (num 1152) G.alpha) G.beta))
  apply second_mark_cancel q K 2 (by decide)
  change Marked S trueParam (2*(deepEntry*z.u))
  refine secondGenerated_marked q K ((δ*z.u)*(8*H-1152*a*b)) _ (Marked.mul_left hu' hk) ?_
  rw [show 2*(deepEntry*z.u)-δ*z.u*(8*H-1152*a*b)=
    (2*deepEntry-δ*(8*H-1152*a*b))*z.u by ring]
  exact hD

theorem second_deep_impossible (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) (hq : secondGood q) : False := by
  let z := secondOriginalEvenRow
  rcases le_or_gt (secondV q (z.t*(z.t^2/z.c))) 1 with h|h
  · exact second_shallow_impossible q A B F hd ht hc h hq
  exact second_steep_impossible q A B F hd ht hc h hq

theorem second_quartic_even (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hs : secondV q secondOriginalEvenRow.s≤secondV q secondOriginalEvenRow.t) :
    Even (secondInertia q) := by
  by_contra h
  obtain ⟨hc,A,B,F,_⟩ := second_deep_only q hq (Nat.not_even_iff_odd.mp h) ha hd hf ht hs
  exact second_deep_impossible q A B F hd ht hc hq

#print axioms second_steep_impossible
#print axioms second_deep_impossible
#print axioms second_quartic_even

end
end MultiplicationBudget.BReflection.Semilinear
