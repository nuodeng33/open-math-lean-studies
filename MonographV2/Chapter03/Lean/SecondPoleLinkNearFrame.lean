import SecondPoleLinkNearPair
import SecondPoleLinkLowProjection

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

open SecondPole

structure SecondNearFrame (q : SecondActualPrime) (A B : PencilSource) : Prop where
  pos : 0<secondV q A
  small : secondV q A<1
  big : 1≤secondV q B
  left : secondV q A=max (max (secondV q secondOriginalEvenRow.a) (secondV q secondOriginalEvenRow.f))
    (secondV q trueParam)
  right : secondV q B=max (max (secondV q secondOriginalOddRow.b) (secondV q secondOriginalOddRow.g)) 1
  param : secondV q trueParam≤secondV q A
  a : secondV q secondOriginalEvenRow.a≤secondV q A
  b : secondV q secondOriginalOddRow.b≤secondV q B
  f : secondV q secondOriginalEvenRow.f≤secondV q A
  g : secondV q secondOriginalOddRow.g≤secondV q B
  alpha : secondV q actualSecondShiftedA≤secondV q A
  beta : secondV q secondFiniteShiftedB≤secondV q B
  s : secondV q (secondOriginalEvenRow.s/secondOriginalEvenRow.t)≤secondV q A
  r : secondV q (secondOriginalOddRow.r/secondOriginalEvenRow.t)≤secondV q B
  pairA : secondV q (8*actualSecondShiftedA+3*(secondOriginalEvenRow.s/secondOriginalEvenRow.t))<secondV q A
  pairB : secondV q (8*secondFiniteShiftedB+3*(secondOriginalOddRow.r/secondOriginalEvenRow.t))<secondV q B
  missA : secondV q (secondOriginalEvenRow.s/secondOriginalEvenRow.t)<secondV q A →
    secondV q actualSecondShiftedA<secondV q A ∧ secondV q secondOriginalEvenRow.f<secondV q A
  missB : secondV q (secondOriginalOddRow.r/secondOriginalEvenRow.t)<secondV q B →
    secondV q secondFiniteShiftedB<secondV q B ∧ secondV q secondOriginalOddRow.g<secondV q B
  product : secondV q (secondOriginalEvenRow.s/secondOriginalEvenRow.t)*
    secondV q (secondOriginalOddRow.r/secondOriginalEvenRow.t)<secondV q A*secondV q B

theorem second_near_exists (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.c≤secondV q secondOriginalEvenRow.t)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t) :
    ∃ A B, SecondNearFrame q A B := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam≤V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1≤V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a≤V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f≤V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b≤V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g≤V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hp := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁
  have hbp := zero_lt_one.trans_le h₂
  have ha0 := (_root_.map_ne_zero V).mp hp.ne'
  have hb0 := (_root_.map_ne_zero V).mp hbp.ne'
  obtain ⟨ha₂,hf₂⟩ := actualSecondHigh_a_f_small q hq ha hf
  have hA' : V A<1 := hA.trans_lt (max_lt (max_lt ha₂ hf₂) (secondAdic_trueParam_small q))
  have hrat : V (algebraMap ℚ PencilSource (3/8))≤1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have h30 : V (secondOriginalTargetLabels 30)=V trueParam := by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h29 : V (secondOriginalTargetLabels 29)=1 := by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
  have hα : V actualSecondShiftedA≤V A := by
    apply V.map_sub_le h₃
    rw [map_mul,h30]
    exact (mul_le_of_le_one_left zero_le hrat).trans h₁
  have hβ : V secondFiniteShiftedB≤V B := by
    apply V.map_sub_le h₅
    rw [map_mul,h29,mul_one]
    exact hrat.trans h₂
  obtain ⟨hS,hR,hS',hR'⟩ := second_near_pair q A B hp hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
    hα hβ ht hc hs
  refine ⟨A,B,hp,hA',h₂,hA,hB,h₁,h₃,h₅,h₄,h₆,hα,hβ,hS,hR,hS',hR',?_,?_,?_⟩
  · intro h
    obtain ⟨o,l,e,w,ho,hl,he,hw,hh⟩ :=
      second_fifth_bound_coeff q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
    exact near_disappears V z.t z.c z.s z.s z.f actualSecondShiftedA o l 0 w e 0 0 _
      (secondAdic_nat_unit q 2 (by decide)) (secondAdic_nat_unit q 3 (by decide))
      (secondAdic_nat_unit q 8 (by decide)) ht hc hp (hS.trans_lt hA') h ho hl
      (by rw [map_zero];exact zero_le) hw he (by rw [map_zero];exact zero_le)
      (by rw [map_zero];exact zero_le) (by unfold z;linear_combination hh) hS'
  · intro h
    obtain ⟨o,l,k,w,p,v,H,ho,hl,hk,hw,hp',hv,hH,_,_,hh⟩ :=
      second_sixth_coefficients q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
    exact near_disappears V z.t z.c z.s u.r u.g secondFiniteShiftedB o l k w p v H _
      (secondAdic_nat_unit q 2 (by decide)) (secondAdic_nat_unit q 3 (by decide))
      (secondAdic_nat_unit q 8 (by decide)) ht hc hbp (hS.trans_lt hA') h ho hl hk hw hp' hv hH hh hR'
  obtain ⟨o,l,e,ho,hl,hξ,hh⟩ := second_actual_fourth q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  have h₀ := (secondFinite_actual_high_bounds q A B hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆).1
  have he := secondFinite_actual_eta_bound q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  change V (z.x*secondFiniteActualH.snd)≤V A*V B at he
  change z.x*secondFiniteActualH.snd=3*e at hξ
  rw [hξ,map_mul,h3,one_mul] at he
  exact near_fourth V z.t z.c z.s u.r o l secondFiniteActualH0.snd e _ _
    (secondAdic_nat_unit q 2 (by decide)) ht hc hs hp hbp ho hl h₀ he hh

#print axioms SecondNearFrame
#print axioms second_near_exists

end
end MultiplicationBudget.BReflection.Semilinear

