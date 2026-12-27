import SecondPoleLinkTerminalTight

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

theorem second_terminal_self_decrease (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) (hcenter : d.AtCenter q)
    (δ : PencilSource) (hμδ : secondV q d.μ≤secondV q δ)
    (hXδ : secondV q (d.μ*secondOriginalEvenRow.x)≤secondV q δ) :
    let v := secondV q
    v (d.μ*secondOriginalEvenRow.x)<v δ ∧
      v ((d.μ*secondOriginalEvenRow.f)*(d.μ*secondOriginalOddRow.g))<v δ*(v d.A*v d.B) := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have hs₀ := (second_fifth_tight q ha hd hf ht hc hs).1
  have hr₀ := (second_sixth_projection q ha hd hf ht hc hhi hs d he).1
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  have hμb := (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.1
  have hnorm := he
  obtain ⟨hm,hsm,ha₀,hb₀,_⟩ := hnorm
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
  have h2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  obtain ⟨ha₂,hf₂⟩ := actualSecondHigh_a_f_small q hq ha hf
  have ha₃ : V A<1 := hA.trans_lt (max_lt (max_lt ha₂ hf₂) (secondAdic_trueParam_small q))

  obtain ⟨hH,hD,hJ⟩ := second_terminal_high q ha hd d he hcenter
  have hX : V (d.μ*z.x)<1 := hcenter.2.2.2.2.2.2.2.2.2.1
  have hδ' := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hm)).trans_le hμδ
  have hη : V (d.μ*(z.x*secondFiniteActualH.snd))≤V δ*(V d.A*V d.B) := by
    rw [←mul_assoc,map_mul,hH]
    exact mul_le_mul_of_nonneg_right hXδ zero_le
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have hfg := terminal_first_bound V d.μ z.x z.f u.g secondFiniteActualH.snd
    secondFiniteActualH0.snd secondFiniteActualH1.snd _ _
    h2 (secondAdic_nat_unit q 4 (by decide)) (secondAdic_nat_unit q 6 (by decide))
    hδ' hX hμδ hXδ hη hD hJ secondFiniteActual_high_zero
  have hzero := terminal_high_zero V d.μ z.f u.g secondFiniteActualH0.snd _ _
    h2 h3 hδ' hμδ hD hfg
  have htight := second_terminal_tight q hq ha hd hf ht hc hhi hs d he hcenter
  have ha' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha₀)
  have hb' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb₀)
  have hf' : V (d.μ*z.f)≤V d.A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h₄ zero_le).trans hμA
  have hr' : V (d.μ^2*u.r)≤V d.B := by
    rw [pow_two,mul_assoc,map_mul]
    exact (mul_le_mul_of_nonneg_left hR zero_le).trans hμB'
  have hsr := terminal_mixed_product V d.μ δ d.A d.B z.f u.g z.s u.r
    h2 hμδ ha' hb' hf' hr' htight.1 htight.2 hfg
  obtain ⟨o,l,e,ho,hl,hξ,hrow⟩ := second_actual_fourth q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
  have h := terminal_eta_small V d.μ z.t z.c δ d.A d.B A B z.s u.r o l e
    secondFiniteActualH0.snd h2 hσ hsm hμδ ht' ha₃ ha' hb' hμA hμB' hS ho hl hzero hsr hrow
  have h' : V (d.μ*z.x)*V secondFiniteActualH.snd<V δ*(V d.A*V d.B) := by
    rw [←map_mul,mul_assoc,hξ,map_mul,map_mul,h3,one_mul]
    rwa [map_mul] at h
  rw [hH] at h'
  exact ⟨(mul_lt_mul_iff_left₀ (mul_pos ha' hb')).mp h',hfg⟩

theorem second_terminal_x_small (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) (hcenter : d.AtCenter q) :
    let v := secondV q
    v secondOriginalEvenRow.x<1 ∧
      v ((d.μ*secondOriginalEvenRow.f)*(d.μ*secondOriginalOddRow.g))<v d.μ*(v d.A*v d.B) := by
  let f := second_terminal_self_decrease q hq ha hd hf ht hc hhi hs d he hcenter
  let v := secondV q
  let X := d.μ*secondOriginalEvenRow.x
  have hX : v X<v d.μ := lt_of_not_ge (fun h => (f X h le_rfl).1.false)
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr he.1)
  refine ⟨?_,(f d.μ le_rfl hX.le).2⟩
  change v (d.μ*secondOriginalEvenRow.x)<v d.μ at hX
  rw [map_mul] at hX
  exact (mul_lt_mul_iff_right₀ hp).mp (by rw [mul_one];exact hX)

#print axioms second_terminal_self_decrease
#print axioms second_terminal_x_small

end
end MultiplicationBudget.BReflection.Semilinear

