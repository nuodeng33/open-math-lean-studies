import SecondPoleLinkSingleEnd
import SecondPoleLinkSteep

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


theorem second_deep_facts (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1) :
    let v := secondV q
    let M := v A*v B
    let R := secondPureIntercept
    v (R.coeff 6).fst≤v A ∧ v (R.coeff 5).snd≤v B ∧
      v (3*squareMixedIntercept.snd)≤M ∧ v deepTop≤M := by
  let v := secondV q
  have hp := zero_lt_one.trans_le F.big
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨a₀,_,_,b₀,_,_,ha₀',hb₀',ha₀,_,_,_,hb₀,_⟩ :=
    second_cubic_read q A B hA0 hB0 F.small.le F.param F.big F.a F.b hd F.f F.g 0 A B
      (by rw [map_zero];exact zero_lt_one) F.pos hp F.small
      (by rw [map_zero,zero_mul];exact zero_le)
      (by rw [map_zero,zero_mul];exact zero_le) F.alpha F.beta
  obtain ⟨c₀,_,_,hc₀',hc₀,_⟩ := second_far_cube_read q A B F.bounds hd
  rw [ha₀'] at ha₀
  rw [hb₀'] at hb₀
  rw [hc₀'] at hc₀
  refine ⟨ha₀,hb₀,hc₀,?_⟩
  unfold deepTop
  apply v.map_sub_le
  · rw [map_mul,show v 8=1 from secondAdic_nat_unit q 8 (by decide),one_mul,map_mul,
      (second_intermediate_units q).1,mul_one]
    exact F.param.trans (le_mul_of_one_le_right zero_le F.big)
  rw [mul_assoc,map_mul,show v 192=1 from secondAdic_nat_unit q 192 (by decide),one_mul,map_mul]
  exact mul_le_mul F.alpha F.beta zero_le zero_le

theorem second_small_entries (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hl : secondV q (secondOriginalEvenRow.t*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c))≤1) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    v (z.t*z.f)≤v A ∧ v (z.t*u.g)≤v B ∧ v (z.t*deepEntry)≤v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let δ := z.t^2/z.c
  have htp := zero_lt_one.trans ht
  have hδ : v δ≤1 := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact (div_le_one₀ ((pow_pos htp 2).trans hc)).mpr hc.le
  obtain ⟨hp,hq,hr,hk⟩ := second_deep_facts q A B F hd
  obtain ⟨ha,hb⟩ := second_deep_pure_low q A B F hd ht hc
  have hm := second_deep_mixed_low q A B F hd ht hc
  have h₂ : v 2=1 := secondAdic_nat_unit q 2 (by decide)
  have h₈ : v 8=1 := secondAdic_nat_unit q 8 (by decide)
  exact ⟨deep_small_f v z.t δ (-8*a) _ z.f _ h₂ hδ hl
    (by rw [map_mul,v.map_neg,h₈,one_mul];exact F.alpha) hp ha,
    deep_small_f v z.t δ (-8*b) _ u.g _ h₂ hδ hl
      (by rw [map_mul,v.map_neg,h₈,one_mul];exact F.beta) hq hb,
    deep_small_f v z.t δ deepTop _ deepEntry M h₂ hδ hl hk hr hm⟩

#print axioms second_deep_facts
#print axioms second_small_entries




theorem second_small_seventh (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hl : secondV q (secondOriginalEvenRow.t*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c))≤1) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v (z.c*secondFiniteActualH0.snd)≤v z.t*(v A*v B) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let H := secondFiniteActualH.snd
  let σ := z.c/z.t^2
  have hp := zero_lt_one.trans_le F.big
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  have htp := zero_lt_one.trans ht
  have hcp := (pow_pos htp 2).trans hc
  have htc := (show v z.t<v z.t^2 by rw [pow_two];exact lt_mul_of_one_lt_left htp ht).trans hc
  have h₂ : v 2=1 := secondAdic_nat_unit q 2 (by decide)
  have h₃ : v 3=1 := secondAdic_nat_unit q 3 (by decide)
  have ht₁ (x : PencilSource) (hx : v x≤1) : v x≤v z.t := hx.trans ht.le
  have hη : v (z.c*(z.x*H))≤v z.t*M :=
    (deep_times' v z.t z.c _ _ htp hcp).mpr (second_deep_eta q A B F hd ht hc).le
  obtain ⟨htf,htg,hj⟩ := second_small_entries q A B F hd ht hc hl
  have hs : v z.s≤1 := F.s.trans F.small.le
  have hs₂ : v (z.s^2)≤1 := by rw [map_pow];exact pow_le_one₀ zero_le hs
  have hts : v (z.t*(σ*z.s))≤v A := by
    obtain ⟨O,L,E,W,ho,hl',he,hw,h⟩ := second_fifth_bound_coeff q A B hA0 hB0
      F.small.le F.param F.big F.a F.b hd F.f F.g
    refine deep_scaled_s v z.t z.c z.f z.s _ h₂ htp htf ?_
    rw [show 2*z.c*z.s-z.t^2*z.f=z.s*E+z.s^2*W-O-z.t*L by linear_combination h]
    apply v.map_sub_le
    · apply v.map_sub_le _ (ho.trans (le_mul_of_one_le_left zero_le ht.le))
      apply v.map_add_le
      · rw [map_mul];exact ((mul_le_of_le_one_right zero_le he).trans F.s).trans
          (le_mul_of_one_le_left zero_le ht.le)
      rw [map_mul];exact mul_le_mul (ht₁ _ hs₂) hw zero_le zero_le
    rw [map_mul];exact mul_le_mul_of_nonneg_left hl' zero_le
  have htr : v (z.t*(σ*u.r))≤v B := by
    obtain ⟨O,L,K,W,P,S,E,ho,hl',hk,hw,hp',hs',_,_,he,h⟩ := second_sixth_coefficients
      q A B hA0 hB0 F.small.le F.param F.big F.a F.b hd F.f F.g
    refine deep_scaled_s v z.t z.c u.g u.r _ h₂ htp htg ?_
    rw [h]
    have h₁ : v (z.c*E)≤v z.t*v B := by
      rw [map_mul]
      rw [map_mul] at hη
      exact ((mul_le_mul_of_nonneg_left he zero_le).trans hη).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le F.small.le) zero_le)
    have h₂' : v (P-2*S*z.s)≤1 := by
      apply v.map_sub_le hp'
      rw [map_mul,map_mul,h₂,one_mul];exact (mul_le_of_le_one_left zero_le hs').trans hs
    apply v.map_add_le
    · apply v.map_add_le
      · apply v.map_add_le
        · apply v.map_sub_le (v.map_sub_le h₁ (ho.trans (le_mul_of_one_le_left zero_le ht.le)))
          rw [map_mul];exact mul_le_mul_of_nonneg_left hl' zero_le
        rw [map_mul];exact mul_le_mul (ht₁ _ hs) hk zero_le zero_le
      rw [map_mul];exact mul_le_mul (ht₁ _ hs₂) hw zero_le zero_le
    rw [map_mul];exact ((mul_le_of_le_one_right zero_le h₂').trans F.r).trans
      (le_mul_of_one_le_left zero_le ht.le)
  obtain ⟨O,L,Q,E,e,ho,hl',hq,he,hh,h⟩ := second_seventh_coefficients q A B hA0 hB0
    F.small.le F.param F.big F.a F.b hd F.f F.g ht htc F.scaledS F.scaledR
  change z.x*H=3*e at hh
  rw [hh,mul_left_comm,map_mul,h₃,one_mul] at hη
  unfold deepEntry at hj
  rw [show secondOriginalEvenRow.x*secondFiniteActualH.snd=3*e from hh] at hj
  exact deep_small_seven v z.t z.c a b z.f u.g (σ*u.r) (σ*z.s) e secondFiniteActualH1.snd
    secondFiniteActualH0.snd O L Q E _ _ ht hc (secondAdic_nat_unit q) F.alpha F.beta F.f F.g
    htf htg hts htr hη hj ho hl' hq he h

#print axioms second_small_seventh




theorem second_shallow_resonance (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hl : secondV q (secondOriginalEvenRow.t*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c))≤1)
    (hH : secondV q secondFiniteActualH.snd<secondV q A*secondV q B)
    (hx : secondV q (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)<
      secondV q secondOriginalEvenRow.x) :
    let R := secondPureIntercept
    secondV q (3*squareMixedIntercept.snd-72*(actualSecondShiftedA*(R.coeff 5).snd+
        secondFiniteShiftedB*(R.coeff 6).fst))<secondV q A*secondV q B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let δ := z.t^2/z.c
  let t := z.t
  let H := secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  let p := (secondPureIntercept.coeff 6).fst
  let w := (secondPureIntercept.coeff 5).snd
  let r := 3*squareMixedIntercept.snd
  let D := deepEntry
  let K := deepTop
  have htp := zero_lt_one.trans ht
  have hcp := (pow_pos htp 2).trans hc
  have hp := zero_lt_one.trans_le F.big
  have hm : 0<M := mul_pos F.pos hp
  have hδ : v δ<1 := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact (div_lt_one₀ hcp).mpr hc
  have hη := second_deep_eta q A B F hd ht hc
  have hJ := deep_small_j v t z.c z.x H J secondFiniteActualH0.snd M
    (secondAdic_nat_unit q 6 (by decide)) htp hcp hm hx hδ.le hη
    (second_small_seventh q A B F hd ht hc hl) secondFiniteActual_high_zero
  obtain ⟨h₁,h₂⟩ := second_deep_pure_low q A B F hd ht hc
  have h₃ := second_deep_mixed_low q A B F hd ht hc
  have h₄ : v (a*(w+2*t*u.g-t*δ*(-8*b)))<M := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right F.alpha zero_le).trans_lt
      (mul_lt_mul_of_pos_left (h₂.trans_lt (mul_lt_of_lt_one_left hp hδ)) F.pos)
  have h₅ : v (b*(p+2*t*z.f-t*δ*(-8*a)))<M := by
    rw [mul_comm,map_mul]
    exact (mul_le_mul_of_nonneg_left F.beta zero_le).trans_lt
      (mul_lt_mul_of_pos_right (h₁.trans_lt (mul_lt_of_lt_one_left F.pos hδ)) hp)
  have htH : v (t*δ*H)<M := by rw [map_mul];exact (mul_le_of_le_one_left zero_le hl).trans_lt hH
  have num (n : ℕ) (hn : n≠0) (y : PencilSource) (hy : v y<M) : v (n*y)<M := by
    rw [map_mul,show v n=1 from secondAdic_nat_unit q n hn,one_mul];exact hy
  have h : v (r+2*t*D-t*δ*K-72*(a*(w+2*t*u.g-t*δ*(-8*b))+b*(p+2*t*z.f-t*δ*(-8*a)))-
        48*(t*J)+24*(t*(z.x*H))+8*(t*δ*H))<M := by
    exact v.map_add_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt
      (h₃.trans_lt (mul_lt_of_lt_one_left hm hδ)) (num 72 (by decide) _ (v.map_add_lt h₄ h₅)))
      (num 48 (by decide) _ hJ)) (num 24 (by decide) _ (hη.trans_le
        (mul_le_of_le_one_left zero_le hδ.le)))) (num 8 (by decide) _ htH)
  have hd' : D=24*J+72*(a*u.g+b*z.f)-12*(z.x*H) := rfl
  have hk : K=8*H-1152*a*b := by unfold K H a b deepTop;rw [second_normal_top];ring
  change v (r-72*(a*w+b*p))<M
  rw [hd',hk] at h
  convert h using 2
  ring

#print axioms second_shallow_resonance




structure SecondDeepGenerated (S : Subring PencilSource) : Prop where
  a : Marked S trueParam secondOriginalEvenRow.a
  b : secondOriginalOddRow.b∈S
  d : secondOriginalEvenRow.d∈S
  f : Marked S trueParam secondOriginalEvenRow.f
  g : secondOriginalOddRow.g∈S
  j : Marked S trueParam secondFiniteActualH1.snd
  k : Marked S trueParam secondFiniteActualH0.snd
  e : Marked S trueParam (secondOriginalEvenRow.x*secondFiniteActualH.snd)
  n : secondTrueY 27∈S
  alpha : Marked S trueParam actualSecondShiftedA
  beta : secondFiniteShiftedB∈S
  H : Marked S trueParam secondFiniteActualH.snd

theorem second_deep_rank (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hH : secondV q secondFiniteActualH.snd<secondV q A*secondV q B)
    (hA : secondV q A=secondV q trueParam) (hB : secondV q B=1)
    (p r : PencilSource) (hp : secondV q p≤1) (hr : secondV q r≤1)
    (derive : ∀ K : IntermediateField ℚ (secondK q),
      let S := secondGenerated q K
      p∈S → r∈S → SecondDeepGenerated S →
      (∀ j : Fin 31, squareKnown j → secondTrueY j∈S) →
      Marked S trueParam (secondPureIntercept.coeff 6).fst ∧
      (secondPureIntercept.coeff 5).snd∈S ∧ Marked S trueParam (3*squareMixedIntercept.snd)) :
    False := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  have ht' := F.pos.trans_eq hA
  have ht0 := (_root_.map_ne_zero v).mp ht'.ne'
  obtain ⟨hf,hg,_,_,hK,hJ⟩ := second_far_deep q A B F hd ht hc
  have hη := F.eta
  rw [hA,hB,mul_one] at hK hJ hη hH
  rw [hA] at hf
  rw [hB] at hg
  have ha : v (a/trueParam)≤1 := by
    rw [map_div₀];exact (div_le_one₀ ht').mpr (F.alpha.trans hA.le)
  refine second_source_rank q (a/trueParam) b z.d p r ha
    (F.beta.trans hB.le) hd hp hr ?_
  intro K
  dsimp only
  intro ha' hb' hd' hp' hr' known
  let S := secondGenerated q K
  have mark (x : PencilSource) (h : v x<v trueParam) : Marked S trueParam x := by
    apply secondGenerated_small q K
    rw [map_div₀];exact (div_lt_one₀ ht').mpr h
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
  have hH' := mark _ hH
  have hN : secondN∈S := by
    have h := Marked.add hH' (Marked.neg
      (Marked.mul_right (Marked.mul_left (show (120:PencilSource)∈S from natCast_mem S 120) hα) hb'))
    change Marked S trueParam (secondFiniteActualH.snd+
      -(120*actualSecondShiftedA*secondFiniteShiftedB)) at h
    rwa [second_normal_top,add_right_comm,add_neg_cancel,zero_add,Marked,
      mul_div_cancel_left₀ _ ht0] at h
  have hn := S.add_mem hN (S.mul_mem (S.mul_mem (S.mul_mem (show (7:PencilSource)∈S from natCast_mem S 7) h30) h29) heighth)
  change secondN+7*secondTrueY 30*secondTrueY 29*(1/8)∈S at hn
  rw [secondN,show 7*secondTrueY 30*secondTrueY 29*(1/8)=7*secondTrueY 30*secondTrueY 29/8 by ring,
    sub_add_cancel] at hn
  have G : SecondDeepGenerated S := ⟨ha₀,hb₀,hd',mark z.f hf,secondGenerated_small q K u.g hg,
    mark _ hJ,mark _ hK,mark _ hη,hn,hα,hb',hH'⟩
  obtain ⟨h6,h5,h3⟩ := derive K hp' hr' G known
  exact second_square_recover q A B F.bounds hd K ⟨G.a,G.b,G.d,G.f,G.g,G.j,G.k,G.e,h6,h5,
    second_mark_cancel q K 3 (by decide) _ h3,G.n⟩ known

theorem second_shallow_impossible (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hl : secondV q (secondOriginalEvenRow.t*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c))≤1)
    (hq : secondGood q) : False := by
  let v := secondV q
  let p := (secondPureIntercept.coeff 6).fst
  let w := (secondPureIntercept.coeff 5).snd
  obtain ⟨hH,hA,hB,hx⟩ := second_deep_retains q hq A B F hd ht hc
  obtain ⟨hp,hw,_⟩ := second_deep_facts q A B F hd
  have h := second_shallow_resonance q A B F hd ht hc hl hH hx
  dsimp only at h
  rw [hA,hB,mul_one] at h
  refine second_deep_rank q A B F hd ht hc hH hA hB (p/trueParam) w
    (by rw [map_div₀];exact (div_le_one₀ (F.pos.trans_eq hA)).mpr (hp.trans hA.le))
    (hw.trans hB.le) ?_
  intro K
  dsimp only
  intro hp' hw' G _
  let S := secondGenerated q K
  have hp₀ : Marked S trueParam p := hp'
  exact ⟨hp₀,hw',secondGenerated_marked q K _ _
    (Marked.mul_left (show (72:PencilSource)∈S from natCast_mem S 72)
      (Marked.add (Marked.mul_right G.alpha hw') (Marked.mul_left G.beta hp₀))) h⟩

#print axioms SecondDeepGenerated
#print axioms second_deep_rank
#print axioms second_shallow_impossible

end
end MultiplicationBudget.BReflection.Semilinear
