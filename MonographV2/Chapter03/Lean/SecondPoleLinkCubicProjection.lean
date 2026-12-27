import SecondPoleLinkCubicInput
import SecondPoleLinkLowProjection
import SecondPoleLinkCenterProof
import SecondPoleLinkCubicLow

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

open MultiplicationBudget.PencilTwist.Terminal SecondPole

theorem second_middle_unit (q : SecondActualPrime)
    (d : SecondMiddle q) (he : d.Normalized q) (hlo : d.LowerRows q)
    (hs : IsLocalRing.residue (secondDVR q) d.S=1) :
    let ρ := IsLocalRing.residue (secondDVR q)
    ρ (d.w 1)≠0 ∨ ρ (d.y 1)≠0 := by
  let ρ := IsLocalRing.residue (secondDVR q)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hA,hB,hq,_⟩ := he
  obtain ⟨h4,h5,h6,h7,h8,h9,h10⟩ := hlo
  by_contra h
  obtain ⟨hf,hg⟩ := not_or.mp h
  have hf := not_not.mp hf
  have hg := not_not.mp hg
  rw [hf] at h5
  rw [hg] at h6
  have hx : ρ (d.w 2)=0 := by linear_combination h5/2
  have hy : ρ (d.y 2)=0 := by linear_combination h6/2
  rw [hf,hx] at h8
  rw [hg,hy] at h9
  have ha : ρ (d.w 0)=0 := by linear_combination -h8/8
  have hb : ρ (d.y 0)=0 := by linear_combination -h9/8
  have hQ : ρ (d.w 3)≠0 := fun h₀ => hA ⟨ha,hf,hx,h₀⟩
  have hR := (mul_eq_zero.mp hq).resolve_left hQ
  rw [hs,hf,hg,hx,hy] at h4 h7 h10
  have hη : ρ (d.y 5)=0 := by linear_combination -3*h4
  rw [hη] at h7 h10
  have hJ : ρ d.J=0 := by linear_combination -h7
  rw [hJ,ha,hb] at h10
  exact hB ⟨hb,hg,hy,hR,by linear_combination 3*h10,hη⟩

theorem second_cubic_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) (hlo : d.LowerRows q) :
    d.Cubics q := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let i := primeToField (secondIdeal q)
  let σ := z.c/z.t^2
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hi := primeToField_injective (secondIdeal q)
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  have hμb := (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.1
  have hnorm := he
  obtain ⟨_,hsm,ha',hb',_,_,hw,hy,_,_,_,_,_,_,hσ,_⟩ := hnorm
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
  have hα : V actualSecondShiftedA ≤ V d.A := by
    have ha₀ : i (d.w 0)=actualSecondShiftedA/d.A := hw 0
    have hu := (hv _).mp ⟨d.w 0,rfl⟩
    rwa [ha₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))] at hu
  have hβ : V secondFiniteShiftedB ≤ V d.B := by
    have hb₀ : i (d.y 0)=secondFiniteShiftedB/d.B := hy 0
    have hu := (hv _).mp ⟨d.y 0,rfl⟩
    rwa [hb₀,map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb'))] at hu
  have hsm₀ := (second_fifth_projection q ha hd hf ht hc hs d he).1
  have hμA : V d.μ*V A≤V d.A := by
    change V A=_ at hA
    rw [hA]
    exact hμa
  have hμB' : V d.μ*V B≤V d.B := by
    change V B=_ at hB
    rw [hB]
    exact hμb
  obtain ⟨c₀,c₁,c₂,d₀,d₁,d₂,_,_,hc₀,hc₁,_,hc₂,hd₀,hd₁,_,hd₂,hrow,hrow'⟩ :=
    second_cubic_read q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
      d.μ d.A d.B hsm (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))
      (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb')) hsm₀ hμA hμB' hα hβ
  intro X hX hS
  have hm : d.μ=σ := hσ hS
  have hs₀ : i (d.w 2)=d.μ^2*z.s/d.A := by
    rw [pow_two,show d.μ*d.μ=d.μ*σ from congrArg (d.μ*·) hm]
    exact hw 2
  have hr₀ : i (d.y 2)=d.μ^2*u.r/d.B := by
    rw [pow_two,show d.μ*d.μ=d.μ*σ from congrArg (d.μ*·) hm]
    exact hy 2
  have hQ : i (d.w 3)=d.μ*(trueParam*Q secondTrueY false)/d.A := by
    rw [←mul_assoc]
    exact hw 3
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have hA₀ := cubic_approximates V i hv z.x z.u d.μ d.A A actualSecondShiftedA z.f z.s
    (trueParam*Q secondTrueY false) c₀ c₁ c₂ X (d.w 0) (d.w 1) (d.w 2) (d.w 3)
    h3 hsm ha' hX (hw 0) (hw 1) hs₀ hQ hμA hc₀ hc₁ hc₂ hrow
  have hB₀ := cubic_approximates V i hv z.x z.u d.μ d.B B secondFiniteShiftedB u.g u.r
    (Q secondTrueY true) d₀ d₁ d₂ X (d.y 0) (d.y 1) (d.y 2) (d.y 3)
    h3 hsm hb' hX (hy 0) (hy 1) hr₀ (hy 3) hμB' hd₀ hd₁ hd₂ hrow'
  have hu : V (d.μ^2*z.u)≤1 := by
    rcases second_middle_unit q d he hlo hS with h|h
    · exact cubic_integral V i hi hv _ _ _ _ _ _ h3 h hA₀
    exact cubic_integral V i hi hv _ _ _ _ _ _ h3 h hB₀
  obtain ⟨U,hU⟩ := (hv _).mpr hu
  rw [←hU] at hA₀ hB₀
  exact ⟨U,hU,cubic_residue V i hi hv _ _ _ _ _ U hA₀,
    cubic_residue V i hi hv _ _ _ _ _ U hB₀⟩

#print axioms second_middle_unit
#print axioms second_cubic_projection

end
end MultiplicationBudget.BReflection.Semilinear

