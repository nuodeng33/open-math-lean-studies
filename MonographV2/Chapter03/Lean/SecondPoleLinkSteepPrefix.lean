import SecondPoleLinkCubicOriginal
import SecondPoleLinkBackwardSolve
import SecondPoleLinkShallowEnd
import SecondPoleLinkSteep

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R] [Nontrivial R] (g : Grade R)

theorem steep_reciprocal {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hY : Above g Y 20) (hT : g.Good T) (hV : g.Good (vOf Y T)) (hW : g.Good (wOf Y T)) :
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    g.Good (shiftR1 Q V U) ∧ g.Good (shiftR2 Q V U) ∧ g.Good (shiftR3 Q V U) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  have hU : g.Good U := by
    have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := gen_sub g (gen_coeff g hV 6) (hW 2)
    have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := gen_sub g (gen_coeff g hV 5) (hW 1)
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  have hQ : Above g Q 8 := hY.quotient (k:=8) hT ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have h8 : V.natDegree%4=0 := by rw [hv.degree]
  have h0 : g.Good (shiftH0 Q V) := hQ.quotient_whole hV hv (by decide) (by decide)
  have h1 := g.good_div_mod (U*shiftH0 Q V) V (g.good_mul hU h0) hV hv.monic h8
  have h2 := g.good_div_mod (U*shiftH1 Q V U) V (g.good_mul hU h1.1) hV hv.monic h8
  have h3 := g.good_div_mod (U*shiftH2 Q V U) V (g.good_mul hU h2.1) hV hv.monic h8
  exact ⟨h1.2,h2.2,h3.2⟩

variable [Algebra ℚ R]

theorem steep_pure {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hY : Above g Y 20)
    (hx : g.pure 0 w.x) (hs : g.pure 2 w.s) (hr : g.pure 1 w.r)
    (hf : g.pure 2 (w.f*w.u)) (hg : g.pure 1 (w.g*w.u))
    (h6 : (secS Y w).coeff 6=0) (h5 : (secS Y w).coeff 5=0) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    g.Good T → g.Good V → g.Good W →
    g.pure 2 ((shiftR0 Q V).coeff 6) ∧ g.pure 1 ((shiftR0 Q V).coeff 5) := by
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let P := shiftR0 Q V
  let D := shiftR1 Q V U
  let E := shiftR2 Q V U
  let H := shiftR3 Q V U
  dsimp only
  intro hT hV hW
  obtain ⟨hD,hE,hH⟩ := steep_reciprocal g hy (section_center Y w) hY hT hV hW
  have hx₂ : g.pure 0 (w.x^2) := by rw [pow_two];exact g.mul hx hx
  have hx₃ : g.pure 0 (w.x^3) := by rw [pow_succ];exact g.mul hx₂ hx
  have h (i : ℕ) :
      g.pure (i%4) (w.x*D.coeff i+w.x^2*E.coeff i+w.x^3*H.coeff i) :=
    by
      simpa only [zero_add] using g.add (g.add (gen_mul g hx (hD i)) (gen_mul g hx₂ (hE i)))
        (gen_mul g hx₃ (hH i))
  obtain ⟨he,hg'⟩ :=
    And.intro (pure_reciprocal_original hy w 6 (by decide)) (pure_reciprocal_original hy w 5 (by decide))
  change (secS Y w).coeff 6=P.coeff 6+w.x*D.coeff 6+w.x^2*E.coeff 6+w.x^3*H.coeff 6+
    w.f*w.u-w.x*w.s at he
  change (secS Y w).coeff 5=P.coeff 5+w.x*D.coeff 5+w.x^2*E.coeff 5+w.x^3*H.coeff 5+
    w.g*w.u-w.x*w.r at hg'
  rw [h6] at he
  rw [h5] at hg'
  constructor
  · change g.pure 2 (P.coeff 6)
    rw [show P.coeff 6=w.x*w.s-w.f*w.u-
      (w.x*D.coeff 6+w.x^2*E.coeff 6+w.x^3*H.coeff 6) by linear_combination -he]
    exact gen_sub g (gen_sub g (g.mul hx hs) hf) (h 6)
  change g.pure 1 (P.coeff 5)
  rw [show P.coeff 5=w.x*w.r-w.g*w.u-
    (w.x*D.coeff 5+w.x^2*E.coeff 5+w.x^3*H.coeff 5) by linear_combination -hg']
  exact gen_sub g (gen_sub g (g.mul hx hr) hg) (h 5)

#print axioms steep_reciprocal
#print axioms steep_pure
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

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


theorem second_steep_data (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hl : 1<secondV q (secondOriginalEvenRow.t*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)))
    (hq : secondGood q) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let δ := z.t^2/z.c
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let H := secondFiniteActualH.snd
    v z.x≤1 ∧ v (δ*z.u)≤1 ∧
      v ((2*z.f-δ*(-8*a))*z.u)<v A ∧ v ((2*u.g-δ*(-8*b))*z.u)<v B ∧
      v ((2*deepEntry-δ*(8*H-1152*a*b))*z.u)<v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let δ := z.t^2/z.c
  let H := secondFiniteActualH.snd
  have hp := zero_lt_one.trans_le F.big
  have hm : 0<M := mul_pos F.pos hp
  have htp := zero_lt_one.trans ht
  have hδ : 0<v δ := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact div_pos (pow_pos htp 2) ((pow_pos htp 2).trans hc)
  obtain ⟨hH,_,_,_⟩ := second_deep_retains q hq A B F hd ht hc
  have hab := second_far_nonzero q hq A B F hd ht hc.le hH
  rw [map_mul] at hab
  have ha : v a=v A := F.alpha.eq_or_lt.resolve_right (by
    intro h
    exact Eq.not_lt hab ((mul_le_mul_of_nonneg_left F.beta zero_le).trans_lt (mul_lt_mul_of_pos_right h hp)))
  have hb : v b=v B := F.beta.eq_or_lt.resolve_right (by
    intro h
    exact Eq.not_lt hab ((mul_le_mul_of_nonneg_right F.alpha zero_le).trans_lt
      (mul_lt_mul_of_pos_left h F.pos)))
  obtain ⟨h₆,h₅,h₃,_⟩ := second_deep_facts q A B F hd
  obtain ⟨hl₆,hl₅⟩ := second_deep_pure_low q A B F hd ht hc
  have hf := steep_entry v z.t δ _ z.f (-8*a) _ F.pos ht hl h₆ hl₆
  have hg := steep_entry v z.t δ _ u.g (-8*b) _ hp ht hl h₅ hl₅
  have hD := steep_entry v z.t δ _ deepEntry deepTop M hm ht hl h₃
    (second_deep_mixed_low q A B F hd ht hc)
  rw [show deepTop=8*H-1152*a*b by unfold H a b deepTop;rw [second_normal_top];ring] at hD
  have hx : v z.x≤1 := by
    by_contra! hx
    obtain ⟨hx₆,_,hx₃⟩ := second_far_infinity q A B F.bounds hd hx
    exact steep_impossible v a b H z.f deepEntry (z.u/z.x^3) δ _ _ (secondAdic_nat_unit q)
      ha hb F.pos hδ hH hf hD hx₆ hx₃
  have h₂ : v 2=1 := secondAdic_nat_unit q 2 (by decide)
  have h₈ : v 8=1 := secondAdic_nat_unit q 8 (by decide)
  have hu : v (δ*z.u)≤1 := by
    have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
    have hB0 := (_root_.map_ne_zero v).mp hp.ne'
    obtain ⟨a₀,a₁,a₂,_,_,_,_,_,ha₀,ha₁,ha₂,_,_,_,_,_,he,_⟩ :=
      second_cubic_read q A B hA0 hB0 F.small.le F.param F.big F.a F.b hd F.f F.g 0 A B
        (by rw [map_zero];exact zero_lt_one) F.pos hp F.small
        (by rw [map_zero,zero_mul];exact zero_le)
        (by rw [map_zero,zero_mul];exact zero_le) F.alpha F.beta
    refine steep_product v δ z.f a z.u _ h₂ h₈ ha F.pos hf ?_
    have h (n : ℕ) (y : PencilSource) (hy : v y≤v A) : v (z.x^n*y)≤v A := by
      rw [map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans hy
    rw [show z.f*z.u=z.x*z.s-(a₀+z.x*a₁+z.x^2*a₂+z.x^3*(-8*a)) by linear_combination he]
    exact v.map_sub_le (by simpa only [pow_one] using h 1 z.s F.s)
      (v.map_add_le (v.map_add_le (v.map_add_le ha₀ (by simpa only [pow_one] using h 1 a₁ ha₁))
        (h 2 a₂ ha₂)) (h 3 (-8*a) (by rw [map_mul,v.map_neg,h₈,one_mul,ha])))
  exact ⟨hx,hu,steep_near v δ z.u _ _ hδ hu hf,steep_near v δ z.u _ _ hδ hu hg,
    steep_near v δ z.u _ _ hδ hu hD⟩

#print axioms second_steep_data




theorem second_steep_prefix (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (K : IntermediateField ℚ (secondK q)) (G : SecondDeepGenerated (secondGenerated q K))
    (known : ∀ j : Fin 31, squareKnown j → secondTrueY j∈secondGenerated q K)
    (ht : trueParam≠0) (hm : trueParam∈secondGenerated q K) :
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let g := sourceGrade (secondGenerated q K) trueParam ht hm
    Above g Y 20 ∧ g.Good T ∧ g.Good (vOf Y T) ∧ g.Good (wOf Y T) := by
  let S := secondGenerated q K
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let v := secondV q
  let g := sourceGrade S trueParam ht hm
  let g₀ := secondFiniteValGrade v (v A) (v B) F.small.le
  have rat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber PencilSource) c) :=
    ⟨rfl,secondGenerated_rat q K c⟩
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy _
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨_,_,hV₀,hP₀,hW₀,hL₀⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b hd F.f F.g
  obtain ⟨_,_,_,_,hξ,hJ,_⟩ := second_dual_heads (hW₀ 2).1 (hW₀ 1).1 (hV₀ 6).1 (hV₀ 5).1
  change secondOriginalEvenRow.x*secondFiniteActualH.snd=3*(P.coeff 11).snd at hξ
  change (tenJ W P L).snd=2*secondFiniteActualH1.snd at hJ
  have he : g.pure 3 (P.coeff 11) := by
    refine ⟨(hP₀ 11).1,second_mark_cancel q K 3 (by decide) _ ?_⟩
    change Marked S trueParam (3*(P.coeff 11).snd)
    rw [←hξ];exact G.e
  have hL : g.pure 3 (L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g) := by
    have h : g₀.pure 3 (L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g) := by
      rw [←show L.coeff 6=w.f from hT.L6,←show L.coeff 5=w.g from hT.L5,
        sub_eq_add_neg,sub_eq_add_neg]
      exact g₀.add (g₀.add (hL₀ 3) (g₀.neg (g₀.period (by decide) (g₀.mul (hW₀ 1) (hL₀ 6)))))
        (g₀.neg (g₀.period (by decide) (g₀.mul (hW₀ 2) (hL₀ 5))))
    refine ⟨h.1,second_mark_cancel q K 2 (by decide) _ ?_⟩
    have hh : 2*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g)=tenJ W P L-P.coeff 11 := by
      rw [tenJ,show L.coeff 6=w.f from hT.L6,show L.coeff 5=w.g from hT.L5]
      ring
    have hh' := congrArg TrivSqZeroExt.snd hh
    change 2*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g).snd+
      0*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g).fst=(tenJ W P L).snd-(P.coeff 11).snd at hh'
    rw [zero_mul,add_zero,hJ] at hh'
    change Marked S trueParam (2*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g).snd)
    rw [hh',sub_eq_add_neg]
    exact Marked.add (Marked.mul_left (show (2:PencilSource)∈S from natCast_mem S 2) G.j) (Marked.neg he.2)
  have label (j : Fin 31) (hj : squareKnown j) : g.pure j.val (Y.coeff j.val) :=
    (second_source_label S ht hm j).mpr (known j hj)
  have high : Above g Y 24 := by
    intro i hi
    rcases lt_or_ge i 31 with h|h
    · let j : Fin 31 := ⟨i,h⟩
      by_cases hj : j=27
      · exact (second_source_label S ht hm j).mpr (by rw [hj];exact G.n)
      have hh : ∀ k : Fin 31, 24≤k.val → k≠27 → squareKnown k := by unfold squareKnown; decide +kernel
      exact label j (hh j hi hj)
    rcases lt_trichotomy i 32 with h'|rfl|h'
    · rw [show i=32-1 by omega,hy.prev (by decide)]
      exact g.zero _
    · rw [hy.top];exact g.period (by decide) g.one
    rw [coeff_eq_zero_of_natDegree_lt (hy.degree.trans_lt h')]
    exact g.zero _
  obtain ⟨ha,hb,hd',hf,hg,_⟩ := second_original_colors
  obtain ⟨h21,hT'⟩ := recover_section g hy w rat high ⟨ha,G.a⟩ ⟨hb,G.b⟩
    ⟨hd',G.d⟩ ⟨hf,G.f⟩ ⟨hg,G.g⟩ (label 22 (by unfold squareKnown;decide))
    (label 21 (by unfold squareKnown;decide)) he hL
  have h20 : Above g Y 20 := h21.lower (k:=20) (label 20 (by unfold squareKnown;decide))
  have hV : g.Good V := high.v hT' hT.cent
  have hW : g.Good W := (g.good_div_mod _ _ hT' hV (v_top hy hT.cent).monic
    (by rw [(v_top hy hT.cent).degree])).1
  exact ⟨h20,hT',hV,hW⟩

#print axioms second_steep_prefix

end
end MultiplicationBudget.BReflection.Semilinear
