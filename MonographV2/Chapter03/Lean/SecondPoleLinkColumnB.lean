import SecondPoleLinkColumnA

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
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


theorem second_column_b_even (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (h₀ : secondV q (secondPureIntercept.coeff 5).snd<1)
    (hβ : secondV q secondFiniteShiftedB<1)
    (hg : secondV q secondOriginalOddRow.g<1) :
    Even (secondInertia q) := by
  let V := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let T := sectionT Y w
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  have hz : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hs : V trueParam<1 := secondAdic_trueParam_small q
  have hParam : V trueParam≤V A := (le_max_right _ _).trans hA.ge
  have hA₀ := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le hParam).ne'
  have hA₁ : V z.a≤V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have hA₂ : V z.f≤V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  obtain ⟨ha',hf'⟩ := actualSecondHigh_a_f_small q hq ha hf
  have hA' : V A<1 := hA.trans_lt (max_lt (max_lt ha' hf') hs)
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  let p := oddColumn V i (V A) (V 1) hA' (map_one V).le hi hv
  have hb' (j : Fin 31) (h : j.val%2=0) (h' : dst₂ j%2=0) :
      p.fst (Y.coeff j.val)=secondY q j := by
    change takeResidue i (secondOriginalDualTarget.coeff j.val).fst=_
    rw [second_label_b j h h']
    exact second_residue_ground q j
  have hc' (j : Fin 31) (h : j.val%2≠0) (h' : dst₂ j%2=0) :
      p.snd (Y.coeff j.val)=secondY q j := by
    change takeResidue i (secondOriginalDualTarget.coeff j.val).snd=_
    rw [second_label_c j h h']
    exact second_residue_ground q j
  have h29 : secondOriginalTargetLabels 29=secondTrueY 29 := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
  have hξ : V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 29)≤1 := by
    rw [map_mul,h29,secondAdic_trueLabels_unit,mul_one]
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have hb : V u.b≤1 := by
    have h := V.map_add_le hβ.le hξ
    unfold secondFiniteShiftedB at h
    rwa [sub_add_cancel] at h
  have hm : V (u.b-3*secondTrueY 29/8)<1 := by
    have h : u.b-3*secondTrueY 29/8=secondFiniteShiftedB := by
      rw [secondFiniteShiftedB,h29,map_div₀,map_ofNat,map_ofNat]
      change u.b-3*secondTrueY 29/8=u.b-3/8*secondTrueY 29
      ring
    rw [h]
    exact hβ
  have hshift := second_residue_center q u.b (secondTrueY 29)
    hb (secondAdic_trueLabels_unit q 29).le hm
  have h29' : p.d Y 7=secondY q 29 := hc' 29 (by decide) (by decide)
  have hb₁ : V u.b≤V 1 := hb.trans (map_one V).ge
  have hg₁ : V u.g≤V 1 := hg.le.trans (map_one V).ge
  refine second_column_polynomial q A 1 hA₀ one_ne_zero hA'.le hParam (map_one V).ge
    hA₁ hb₁ hd hA₂ hg₁ p true
    (hb' 28 (by decide) (by decide)) (hb' 24 (by decide) (by decide))
    (hb' 20 (by decide) (by decide)) h29' (hc' 25 (by decide) (by decide))
    (hc' 21 (by decide) (by decide)) (hc' 17 (by decide) (by decide)) ?_ ?_ ?_ ?_
  · change 8*p.d T 2-3*p.d Y 7=0
    rw [h29',←second_residue_ground]
    change 8*takeResidue i (T.coeff 9).snd-3*takeResidue i (secondTrueY 29)=0
    rw [ht.b]
    exact hshift
  · change takeResidue i ((lOf Y T).coeff 5).snd=0
    rw [ht.L5]
    exact take_small V i hi hv _ hg
  · obtain ⟨_,_,hV,hP,_⟩ := second_undisplaced_grade q A 1 hA₀ one_ne_zero hA'.le
      hParam (map_one V).ge hA₁ hb₁ hd hA₂ hg₁
    have h : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
      rw [ht.P9,ht.P11,mul_assoc]
    change p.snd ((pOf Y T).coeff 9)=0
    rw [h,p.snd_mul rfl (hV 6) (hP 11),p.fst_vanish (hV 6) (by decide),
      p.fst_vanish (hP 11) (by decide),zero_mul,mul_zero,zero_add]
  exact take_small V i hi hv _ h₀

/-- No odd inertia can survive in the intermediate open band of the
original second pencil. All inputs are the original adic coordinates. -/
theorem second_middle_even (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t) :
    Even (secondInertia q) := by
  rcases second_middle_intercept q hq ha hd hf ht hc hhi hs with ⟨h,k,l⟩|⟨h,k,l⟩
  · exact second_column_a_even q hd h k l
  exact second_column_b_even q hq ha hd hf h k l

#print axioms second_column_b_even
#print axioms second_middle_even

end
end MultiplicationBudget.BReflection.Semilinear

