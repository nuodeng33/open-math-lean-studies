import SecondPoleLinkColumnProject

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

theorem second_label_b (j : Fin 31) (h : j.val%2=0) (h' : dst₂ j%2=0) :
    (secondOriginalDualTarget.coeff j.val).fst=secondTrueY j := by
  have hz : secondOriginalDualTarget.coeff j.val=(⟨secondOriginalTargetLabels j,0⟩:DualNumber PencilSource) :=
    (second_dual_ground j).trans (ite_eq_left h)
  rw [hz]
  change secondOriginalTargetLabels j=secondTrueY j
  rw [secondOriginalTargetLabels,scale,h',pow_zero,mul_one]

theorem second_label_a (j : Fin 31) (h : j.val%2=0) (h' : dst₂ j%2=1) :
    (secondOriginalDualTarget.coeff j.val).fst=secondTrueY j*trueParam := by
  have hz : secondOriginalDualTarget.coeff j.val=(⟨secondOriginalTargetLabels j,0⟩:DualNumber PencilSource) :=
    (second_dual_ground j).trans (ite_eq_left h)
  rw [hz]
  change secondOriginalTargetLabels j=secondTrueY j*trueParam
  rw [secondOriginalTargetLabels,scale,h',pow_one]

theorem second_label_c (j : Fin 31) (h : j.val%2≠0) (h' : dst₂ j%2=0) :
    (secondOriginalDualTarget.coeff j.val).snd=secondTrueY j := by
  have hz : secondOriginalDualTarget.coeff j.val=(⟨0,secondOriginalTargetLabels j⟩:DualNumber PencilSource) :=
    (second_dual_ground j).trans (ite_eq_right h)
  rw [hz]
  change secondOriginalTargetLabels j=secondTrueY j
  rw [secondOriginalTargetLabels,scale,h',pow_zero,mul_one]

theorem second_column_a_even (q : SecondActualPrime)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (h₀ : secondV q (secondPureIntercept.coeff 6).fst<secondV q trueParam)
    (hα : secondV q actualSecondShiftedA<secondV q trueParam)
    (hf : secondV q secondOriginalEvenRow.f<secondV q trueParam) :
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
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have hb : 1≤V B := (le_max_right _ _).trans hB.ge
  have hb₀ := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le hb).ne'
  have hb₁ : V u.b≤V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have hg : V u.g≤V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hz' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)
  have hs : V trueParam<1 := secondAdic_trueParam_small q
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  let p := evenColumn V i trueParam hz hs (V B) hi hv
  have hb' (j : Fin 31) (h : j.val%2=0) (h' : dst₂ j%2=0) :
      p.fst (Y.coeff j.val)=secondY q j := by
    change takeResidue i (secondOriginalDualTarget.coeff j.val).fst=_
    rw [second_label_b j h h']
    exact second_residue_ground q j
  have ha' (j : Fin 31) (h : j.val%2=0) (h' : dst₂ j%2=1) :
      p.snd (Y.coeff j.val)=secondY q j := by
    change takeResidue i ((secondOriginalDualTarget.coeff j.val).fst/trueParam)=_
    rw [second_label_a j h h',mul_div_cancel_right₀ _ hz]
    exact second_residue_ground q j
  have h30 : secondOriginalTargetLabels 30=secondTrueY 30*trueParam := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have hξ : V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 30)≤V trueParam := by
    rw [map_mul,h30,map_mul,secondAdic_trueLabels_unit,one_mul]
    apply mul_le_of_le_one_left zero_le
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have ha : V z.a≤V trueParam := by
    have h := V.map_add_le hα.le hξ
    unfold actualSecondShiftedA at h
    rwa [sub_add_cancel] at h
  have hm : V (z.a/trueParam-3*secondTrueY 30/8)<1 := by
    rw [show z.a/trueParam-3*secondTrueY 30/8=actualSecondShiftedA/trueParam by
      rw [actualSecondShiftedA,h30,map_div₀,map_ofNat,map_ofNat]
      change z.a/trueParam-3*secondTrueY 30/8=(z.a-3/8*(secondTrueY 30*trueParam))/trueParam
      field_simp,map_div₀]
    exact (div_lt_one₀ hz').mpr hα
  have hshift := second_residue_center q (z.a/trueParam) (secondTrueY 30)
    (by rw [map_div₀];exact (div_le_one₀ hz').mpr ha) (secondAdic_trueLabels_unit q 30).le hm
  have h30' : p.d Y 7=secondY q 30 := ha' 30 (by decide) (by decide)
  refine second_column_polynomial q trueParam B hz hb₀ hs.le le_rfl hb ha hb₁ hd hf.le hg p false
    (hb' 28 (by decide) (by decide)) (hb' 24 (by decide) (by decide))
    (hb' 20 (by decide) (by decide)) h30' (ha' 26 (by decide) (by decide))
    (ha' 22 (by decide) (by decide)) (ha' 18 (by decide) (by decide)) ?_ ?_ ?_ ?_
  · change 8*p.d T 2-3*p.d Y 7=0
    rw [h30',←second_residue_ground]
    change 8*takeResidue i ((T.coeff 10).fst/trueParam)-3*takeResidue i (secondTrueY 30)=0
    rw [ht.a]
    exact hshift
  · change takeResidue i (((lOf Y T).coeff 6).fst/trueParam)=0
    rw [ht.L6]
    exact take_small V i hi hv _ (by rw [map_div₀];exact (div_lt_one₀ hz').mpr hf)
  · change takeResidue i (((pOf Y T).coeff 10).fst/trueParam)=0
    rw [ht.P10,TrivSqZeroExt.fst_zero,zero_div,take_zero i hi]
  change takeResidue i ((secondPureIntercept.coeff 6).fst/trueParam)=0
  exact take_small V i hi hv _ (by rw [map_div₀];exact (div_lt_one₀ hz').mpr h₀)

#print axioms second_label_a
#print axioms second_label_b
#print axioms second_label_c
#print axioms second_column_a_even

end
end MultiplicationBudget.BReflection.Semilinear

