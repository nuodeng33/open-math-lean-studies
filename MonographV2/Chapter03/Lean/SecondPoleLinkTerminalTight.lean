import SecondPoleLinkTerminalBounds
import SecondPoleLinkTerminalActual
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

theorem second_terminal_tight (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) (hcenter : d.AtCenter q) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    V (2*d.μ^2*z.s-d.μ*z.f)<V d.μ*V d.A ∧
      V (2*d.μ^2*u.r-d.μ*u.g)<V d.μ*V d.B := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have hs₀ := (second_fifth_tight q ha hd hf ht hc hs).1
  have hr₀ := (second_sixth_projection q ha hd hf ht hc hhi hs d he).1
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  have hμb := (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.1
  obtain ⟨hm,hsm,_⟩ := he
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam ≤ V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1 ≤ V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a ≤ V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f ≤ V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b ≤ V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g ≤ V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have ha0 := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁).ne'
  have hb0 := (_root_.map_ne_zero V).mp (zero_lt_one.trans_le h₂).ne'
  have hA' : V A≤1 := hA.trans_le (max_le (max_le ha hf) (secondAdic_trueParam_small q).le)
  have hμA : V d.μ*V A≤V d.A := by
    change V A=_ at hA
    rw [hA]
    exact hμa
  have hμB' : V d.μ*V B≤V d.B := by
    change V B=_ at hB
    rw [hB]
    exact hμb
  have hσ : d.μ=z.c/z.t^2 := hcenter.2.2.1
  have htc : (V z.t)^3=(V z.c)^2 := hcenter.2.2.2.1
  have ht₀ := (zero_lt_one.trans ht).ne'
  have ht' : (V d.μ)^2*V z.t=1 := by
    rw [hσ,map_div₀,map_pow,div_pow,←htc,div_mul_eq_mul_div,←pow_succ,←pow_mul]
    exact div_self (pow_ne_zero 4 ht₀)
  have hS : V (d.μ*z.s)≤V A := by rw [hσ];exact hs₀.trans hA.ge
  have hR : V (d.μ*u.r)≤V B := by rw [hσ];exact hr₀.trans hB.ge
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hm)
  have ha₁ := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha0)
  have hb₁ := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb0)
  have h2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  obtain ⟨ha₂,hf₂⟩ := actualSecondHigh_a_f_small q hq ha hf
  have ha₃ : V A<1 := hA.trans_lt (max_lt (max_lt ha₂ hf₂) (secondAdic_trueParam_small q))
  constructor
  · obtain ⟨o,l,e,w,ho,hl,hE,hW,h⟩ :=
      second_fifth_bound_coeff q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
    have h' := terminal_direction V d.μ z.t z.c z.s z.s z.f A o l 0 w e 0 0
      hσ hsm ht hc ht' ha₁ h2 (hS.trans hA') hS ho hl
      (by rw [map_zero];exact zero_le) hW hE (by rw [map_zero];exact zero_le)
      (by rw [map_zero];exact ha₁) (by linear_combination h)
    rw [show 2*d.μ^2*z.s-d.μ*z.f=d.μ*(2*d.μ*z.s-z.f) by ring,map_mul]
    exact (mul_lt_mul_of_pos_left h' hp).trans_le (mul_le_mul_of_nonneg_left hμA zero_le)
  obtain ⟨o,l,k,w,p,v,H,ho,hl,hk,hw,hp',hv,_,hH,_,h⟩ :=
    second_sixth_coefficients q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
  have h' := terminal_direction V d.μ z.t z.c z.s u.r u.g B o l k w p v H
    hσ hsm ht hc ht' hb₁ h2 (hS.trans hA') hR ho hl hk hw hp' hv (hH ha₃) h
  rw [show 2*d.μ^2*u.r-d.μ*u.g=d.μ*(2*d.μ*u.r-u.g) by ring,map_mul]
  exact (mul_lt_mul_of_pos_left h' hp).trans_le (mul_le_mul_of_nonneg_left hμB' zero_le)

#print axioms second_terminal_tight

end
end MultiplicationBudget.BReflection.Semilinear

