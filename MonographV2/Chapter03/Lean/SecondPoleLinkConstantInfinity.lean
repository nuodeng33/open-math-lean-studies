import SecondPoleLinkConstantSlots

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


theorem second_constant_generate (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (hA : secondV q A=secondV q trueParam) (hB : secondV q B=1)
    (hj : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B)
    (K : IntermediateField ℚ (secondK q)) :
    let S := secondGenerated q K
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    Marked S trueParam actualSecondShiftedA → secondFiniteShiftedB∈S →
    z.d∈S → z.t∈S → Marked S trueParam z.f → u.g∈S →
    secondTrueY 27∈S → secondTrueY 30∈S → secondTrueY 29∈S → SecondSquareGenerated S := by
  let S := secondGenerated q K
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  dsimp only
  intro ha hb hd ht hf hg hn h30 h29
  have hp := F.pos.trans_eq hA
  have ht0 := (_root_.map_ne_zero v).mp hp.ne'
  have num (n : ℕ) : (n:PencilSource)∈S := natCast_mem S n
  have mark (x : PencilSource) (h : v x<v trueParam) : Marked S trueParam x := by
    apply secondGenerated_small q K
    rw [map_div₀];exact (div_lt_one₀ hp).mpr h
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
  have he := F.eta
  have hk := D.hk
  obtain ⟨_,_,h6,h5⟩ := second_constant_pure q A B F D
  have h3 := second_constant_mix_slope q A B F D hj
  dsimp only at h3
  rw [hA,hB,mul_one] at he hk hj h3
  rw [hA] at h6
  rw [hB] at h5
  refine ⟨ha₀,hb₀,hd,hf,hg,mark _ hj,mark _ hk,mark _ he,?_,?_,?_,hn⟩
  · refine secondGenerated_marked q K (-(2*z.t*z.f)) _
      (Marked.neg (Marked.mul_left (S.mul_mem (num 2) ht) hf)) ?_
    rw [sub_neg_eq_add];exact h6
  · refine secondGenerated_near q K (-(2*z.t*u.g)) _
      (S.neg_mem (S.mul_mem (S.mul_mem (num 2) ht) hg)) ?_
    rw [sub_neg_eq_add];exact h5
  refine secondGenerated_marked q K (-(48*z.t*(a*u.g+b*z.f))) _
    (Marked.neg (Marked.mul_left (S.mul_mem (num 48) ht)
      (Marked.add (Marked.mul_right ha hg) (Marked.mul_left hb hf)))) ?_
  rw [sub_neg_eq_add];exact h3

theorem second_constant_flat_retained (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (hA : secondV q A=secondV q trueParam) (hB : secondV q B=1)
    (flat : SecondFlatRows q A B) : False := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  have hp := F.pos.trans_eq hA
  have ha : v (a/trueParam)≤1 := by
    rw [map_div₀];exact (div_le_one₀ hp).mpr (F.alpha.trans hA.le)
  refine second_source_rank q (a/trueParam) b z.d z.t (secondTrueY 27) ha
    (F.beta.trans hB.le) D.hd D.ht (secondAdic_trueLabels_unit q 27).le ?_
  intro K
  dsimp only
  intro ha' hb' hd' ht' hn known
  have hf : Marked (secondGenerated q K) trueParam z.f := by
    apply secondGenerated_small q K
    rw [map_div₀];exact (div_lt_one₀ hp).mpr (flat.f.trans_eq hA)
  have hg := secondGenerated_small q K u.g (flat.g.trans_eq hB)
  have G := second_constant_generate q A B F D hA hB flat.j K ha' hb' hd' ht' hf hg hn
    (known 30 (by unfold squareKnown;decide)) (known 29 (by unfold squareKnown;decide))
  exact second_square_recover q A B F D.hd K G known

theorem second_constant_flat_single (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (hq : secondGood q) (flat : SecondFlatRows q A B)
    (side :
      (secondV q trueParam<secondV q A ∧ secondV q B=1 ∧ secondV q actualSecondShiftedA=secondV q A) ∨
      (secondV q A=secondV q trueParam ∧ 1<secondV q B ∧ secondV q secondFiniteShiftedB=secondV q B)) :
    False := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have h2 : v 2=1 := secondAdic_nat_unit q 2 (by decide)
  have ht : v (2*z.t)≤1 := by rw [map_mul,h2,one_mul];exact D.ht
  obtain ⟨h₆,h₅,_⟩ := second_constant_pure q A B F D
  have hf : v (2*z.t*z.f)<v A := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le ht).trans_lt flat.f
  have hg : v (2*z.t*u.g)<v B := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le ht).trans_lt flat.g
  have h6 := v.map_sub_lt h₆ hf
  have h5 := v.map_sub_lt h₅ hg
  rw [add_sub_cancel_right] at h6 h5
  refine second_single_impossible q hq A B F D.hd flat 0 (by rw [map_zero];exact zero_le) ?_ ?_ side
  · rw [zero_mul,sub_zero];exact h6
  rw [zero_mul,sub_zero];exact h5

#print axioms second_constant_generate
#print axioms second_constant_flat_retained
#print axioms second_constant_flat_single




structure SecondConstantScale (q : SecondActualPrime) (A B : PencilSource) : Prop where
  bounds : SecondTopFrame q A B
  lower : SecondConstantBounds q A B
  pivotA : secondV q trueParam<secondV q A → A=actualSecondShiftedA ∨
    (A=secondOriginalEvenRow.f ∧ secondV q actualSecondShiftedA<secondV q A)
  pivotB : 1<secondV q B → B=secondFiniteShiftedB ∨
    (B=secondOriginalOddRow.g ∧ secondV q secondFiniteShiftedB<secondV q B)
  alpha : secondV q trueParam<secondV q A →
    secondV q secondOriginalEvenRow.f<secondV q A →
    secondV q actualSecondShiftedA=secondV q A
  beta : 1<secondV q B → secondV q secondOriginalOddRow.g<secondV q B →
    secondV q secondFiniteShiftedB=secondV q B
  keepA : secondV q A=secondV q trueParam → A=trueParam
  keepB : secondV q B=1 → B=1
  lost : secondV q trueParam<secondV q A → 1<secondV q B → secondLostControl q A B
  x : 1<secondV q secondOriginalEvenRow.x →
    secondV q secondFiniteActualH.snd<secondV q A*secondV q B ∧
    secondV q secondFiniteActualH1.snd<secondV q A*secondV q B
  u : secondV q secondOriginalEvenRow.x≤1 → 1<secondV q secondOriginalEvenRow.u →
    SecondFlatRows q A B

theorem second_constant_scale (q : SecondActualPrime)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : secondV q secondOriginalEvenRow.t≤1)
    (hc : 1<secondV q secondOriginalEvenRow.c) (h : secondConstantFrame q) :
    ∃ A B, SecondConstantScale q A B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  obtain ⟨A,B,hA0,_,hA,hP,hB,pa,pb,ha,hb,hf,hg,hα,hβ,he',hs',hr',he,hs,hr,hk,hl,hx,hu⟩ := h
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hA0)
  have h₁ : v (z.c*z.s)≤v A := by
    rw [map_mul,mul_comm]
    rw [map_inv₀] at hs'
    exact (le_div_iff₀ (zero_lt_one.trans hc)).mp (by rw [div_eq_mul_inv];exact hs')
  have h₂ : v (z.c*u.r)≤v B := by
    rw [map_mul,mul_comm]
    rw [map_inv₀] at hr'
    exact (le_div_iff₀ (zero_lt_one.trans hc)).mp (by rw [div_eq_mul_inv];exact hr')
  refine ⟨A,B,⟨hp,hA,hB,hP,ha,hb,hf,hg,hα,hβ,hs.le,hr.le,he⟩,
    ⟨hd,ht,hc,h₁,h₂,he'.trans_eq (mul_comm _ _),hk⟩,?_,?_,?_,?_,?_,?_,hl,hx,?_⟩
  · intro h'
    rcases pa with h|⟨h,_⟩|⟨h,_,hh⟩
    · exact (h'.ne (congrArg v h.symm)).elim
    · exact Or.inl h
    exact Or.inr ⟨h,hh⟩
  · intro h'
    rcases pb with h|⟨h,_⟩|⟨h,_,hh⟩
    · rw [h,map_one] at h';exact h'.false.elim
    · exact Or.inl h
    exact Or.inr ⟨h,hh⟩
  · intro hl' hf'
    rcases pa with h|⟨h,_⟩|⟨h,_⟩
    · exact (hl'.ne (congrArg v h.symm)).elim
    · exact congrArg v h.symm
    exact (hf'.ne (congrArg v h.symm)).elim
  · intro hl' hg'
    rcases pb with h|⟨h,_⟩|⟨h,_⟩
    · rw [h,map_one] at hl';exact hl'.false.elim
    · exact congrArg v h.symm
    exact (hg'.ne (congrArg v h.symm)).elim
  · intro hA'
    rcases pa with h|⟨_,hh⟩|⟨_,hh,_⟩
    · exact h
    · exact (hh.ne hA'.symm).elim
    exact (hh.ne hA'.symm).elim
  · intro hB'
    rcases pb with h|⟨_,hh⟩|⟨_,hh,_⟩
    · exact h
    · exact (hh.ne hB'.symm).elim
    exact (hh.ne hB'.symm).elim
  intro hx' hu'
  obtain ⟨hf',hg',_,hj,_⟩ := hu hx' hu'
  exact ⟨hf',hg',hk,hj⟩

theorem second_constant_not_flat (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (C : SecondConstantScale q A B)
    (flat : SecondFlatRows q A B) : False := by
  let F := C.bounds
  let D := C.lower
  rcases F.param.eq_or_lt with hA|hA
  · rcases F.big.eq_or_lt with hB|hB
    · exact second_constant_flat_retained q A B F D hA.symm hB.symm flat
    exact second_constant_flat_single q A B F D hq flat (Or.inr ⟨hA.symm,hB,C.beta hB flat.g⟩)
  rcases F.big.eq_or_lt with hB|hB
  · exact second_constant_flat_single q A B F D hq flat (Or.inl ⟨hA,hB.symm,C.alpha hA flat.f⟩)
  exact flat.f.ne ((C.lost hA hB).2 (C.alpha hA flat.f) (C.beta hB flat.g) flat.j).1

theorem second_constant_u_integral (q : SecondActualPrime) (hq : secondGood q)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : secondV q secondOriginalEvenRow.t≤1)
    (hc : 1<secondV q secondOriginalEvenRow.c) (h : secondConstantFrame q)
    (hx : secondV q secondOriginalEvenRow.x≤1) :
    secondV q secondOriginalEvenRow.u≤1 := by
  obtain ⟨A,B,C⟩ := second_constant_scale q hd ht hc h
  exact le_of_not_gt fun hu => second_constant_not_flat q hq A B C (C.u hx hu)

#print axioms SecondConstantScale
#print axioms second_constant_scale
#print axioms second_constant_not_flat
#print axioms second_constant_u_integral




theorem second_constant_n (q : SecondActualPrime) (K : IntermediateField ℚ (secondK q))
    (hH : secondV q secondFiniteActualH.snd<secondV q trueParam) :
    let S := secondGenerated q K
    Marked S trueParam actualSecondShiftedA → secondFiniteShiftedB∈S →
    secondTrueY 30∈S → secondTrueY 29∈S → secondTrueY 27∈S := by
  let S := secondGenerated q K
  let v := secondV q
  have hp : 0<v trueParam := zero_le.trans_lt hH
  have ht0 := (_root_.map_ne_zero v).mp hp.ne'
  dsimp only
  intro ha hb h30 h29
  have hH' : Marked S trueParam secondFiniteActualH.snd := by
    apply secondGenerated_small q K
    rw [map_div₀];exact (div_lt_one₀ hp).mpr hH
  have hN : secondN∈S := by
    have h := Marked.add hH' (Marked.neg
      (Marked.mul_right (Marked.mul_left (show (120:PencilSource)∈S from natCast_mem S 120) ha) hb))
    change Marked S trueParam (secondFiniteActualH.snd+
      -(120*actualSecondShiftedA*secondFiniteShiftedB)) at h
    rwa [second_normal_top,add_right_comm,add_neg_cancel,zero_add,Marked,
      mul_div_cancel_left₀ _ ht0] at h
  have h8 : (1/8:PencilSource)∈S := by
    have h := secondGenerated_rat q K (1/8)
    rwa [map_div₀,map_one,map_ofNat] at h
  have hn := S.add_mem hN (S.mul_mem (S.mul_mem (S.mul_mem (show (7:PencilSource)∈S from natCast_mem S 7) h30) h29) h8)
  change secondN+7*secondTrueY 30*secondTrueY 29*(1/8)∈S at hn
  rwa [secondN,show 7*secondTrueY 30*secondTrueY 29*(1/8)=7*secondTrueY 30*secondTrueY 29/8 by ring,
    sub_add_cancel] at hn

theorem second_constant_x_retained (q : SecondActualPrime) (A B : PencilSource)
    (C : SecondConstantScale q A B) (hA : secondV q A=secondV q trueParam)
    (hB : secondV q B=1) (hx : 1<secondV q secondOriginalEvenRow.x) : False := by
  let F := C.bounds
  let D := C.lower
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let k := z.u/z.x^3
  have hp := F.pos.trans_eq hA
  have h8 : v 8=1 := secondAdic_nat_unit q 8 (by decide)
  obtain ⟨hH,hj⟩ := C.x hx
  rw [hA,hB,mul_one] at hH
  obtain ⟨h6,h5,_⟩ := second_far_infinity q A B F D.hd hx
  change v (-8*a+z.f*k)<v A at h6
  change v (-8*b+u.g*k)<v B at h5
  rw [hA] at h6
  rw [hB] at h5
  have support (K : IntermediateField ℚ (secondK q)) :
      let S := secondGenerated q K
      Marked S trueParam a → b∈S → z.d∈S → z.t∈S → Marked S trueParam z.f → u.g∈S →
      (∀ j : Fin 31, squareKnown j → secondTrueY j∈S) →
      ∀ j : Fin 31, 15≤j.val → secondTrueY j∈S := by
    dsimp only
    intro ha hb hd ht hf hg known
    have h30 := known 30 (by unfold squareKnown;decide)
    have h29 := known 29 (by unfold squareKnown;decide)
    have hn := second_constant_n q K hH ha hb h30 h29
    have G := second_constant_generate q A B F D hA hB hj K ha hb hd ht hf hg hn h30 h29
    exact second_square_recover q A B F D.hd K G known
  rcases le_or_gt (v k) 1 with hk|hk
  · have hf : v (z.f/trueParam)≤1 := by
      rw [map_div₀];exact (div_le_one₀ hp).mpr (F.f.trans hA.le)
    refine second_source_rank q (z.f/trueParam) u.g z.d z.t k hf (F.g.trans hB.le) D.hd D.ht hk ?_
    intro K
    dsimp only
    intro hf' hg' hd ht hk' known
    let S := secondGenerated q K
    have h₈ : (1/8:PencilSource)∈S := by
      have h := secondGenerated_rat q K (1/8)
      rwa [map_div₀,map_one,map_ofNat] at h
    have ha : Marked S trueParam a := by
      refine secondGenerated_marked q K (1/8*(z.f*k)) _
        (Marked.mul_left h₈ (Marked.mul_right (show Marked S trueParam z.f from hf') hk')) ?_
      rw [show -8*a+z.f*k= -8*(a-1/8*(z.f*k)) by ring,map_mul,v.map_neg,h8,one_mul] at h6
      exact h6
    have hb : b∈S := by
      refine secondGenerated_near q K (1/8*(u.g*k)) _ (S.mul_mem h₈ (S.mul_mem hg' hk')) ?_
      rw [show -8*b+u.g*k= -8*(b-1/8*(u.g*k)) by ring,map_mul,v.map_neg,h8,one_mul] at h5
      exact h5
    exact support K ha hb hd ht hf' hg' known
  have hi : v k⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ hk).le
  have h0 : k≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans hk).ne'
  have ha : v (a/trueParam)≤1 := by rw [map_div₀];exact (div_le_one₀ hp).mpr (F.alpha.trans hA.le)
  refine second_source_rank q (a/trueParam) b z.d z.t k⁻¹ ha (F.beta.trans hB.le) D.hd D.ht hi ?_
  intro K
  dsimp only
  intro ha' hb' hd ht hi' known
  let S := secondGenerated q K
  have hf : Marked S trueParam z.f := by
    refine secondGenerated_marked q K (8*a*k⁻¹) _
      (Marked.mul_right (Marked.mul_left (show (8:PencilSource)∈S from natCast_mem S 8)
        (show Marked S trueParam a from ha')) hi') ?_
    rw [show z.f-8*a*k⁻¹=(-8*a+z.f*k)*k⁻¹ by field_simp;ring,map_mul]
    exact (mul_le_of_le_one_right zero_le hi).trans_lt h6
  have hg : u.g∈S := by
    refine secondGenerated_near q K (8*b*k⁻¹) _ (S.mul_mem (S.mul_mem (show (8:PencilSource)∈S from natCast_mem S 8) hb') hi') ?_
    rw [show u.g-8*b*k⁻¹=(-8*b+u.g*k)*k⁻¹ by field_simp;ring,map_mul]
    exact (mul_le_of_le_one_right zero_le hi).trans_lt h5
  exact support K ha' hb' hd ht hf hg known

#print axioms second_constant_n
#print axioms second_constant_x_retained

end
end MultiplicationBudget.BReflection.Semilinear
