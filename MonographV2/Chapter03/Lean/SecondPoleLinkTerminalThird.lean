import SecondPoleLinkCubicProjection
import SecondPoleLinkTerminalFifth
import SecondPoleLinkTerminalBounds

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

theorem second_terminal_third (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) (hc' : d.AtCenter q) :
    let v := secondV q
    (v (secondPureIntercept.coeff 6).fst<v trueParam ∧
      v actualSecondShiftedA<v trueParam ∧ v secondOriginalEvenRow.f<v trueParam) ∨
    (v (secondPureIntercept.coeff 5).snd<1 ∧
      v secondFiniteShiftedB<1 ∧ v secondOriginalOddRow.g<1) := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let i := primeToField (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hi := primeToField_injective (secondIdeal q)
  have hμa := (second_fifth_projection q ha hd hf ht hc hs d he).2.1
  have hμb := (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.1
  have hnorm := he
  obtain ⟨_,hsm,ha',hb',_,_,hw,hy,_⟩ := hnorm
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
  obtain ⟨c₀,c₁,c₂,d₀,d₁,d₂,he₀,he₁,hc₀,hc₁,hc₂,_,hd₀,hd₁,hd₂,_,hrow,hrow'⟩ :=
    second_cubic_read q A B ha0 hb0 hA' h₁ h₂ h₃ h₅ hd h₄ h₆
      d.μ d.A d.B hsm (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha'))
      (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb')) hsm₀ hμA hμB' hα hβ

  obtain ⟨hx,hfg⟩ := second_terminal_x_small q hq ha hd hf ht hc hhi hs d he hc'
  have htight := second_terminal_tight q hq ha hd hf ht hc hhi hs d he hc'
  have hTwo : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h8 : V (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h16 : V (16:PencilSource)=1 := secondAdic_nat_unit q 16 (by decide)
  have hm : 0<V d.μ := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr he.1)
  have hXδ : V (d.μ*z.x)<V d.μ := by
    rw [map_mul]
    exact mul_lt_of_lt_one_right hm hx
  have hX := hXδ.trans hsm
  have hup (h : V (2*d.μ^2*z.u-d.μ*z.x)<V d.μ) : V (d.μ*z.u)<1 := by
    have h' := V.map_add_lt h hXδ
    rw [sub_add_cancel,mul_assoc 2,map_mul,hTwo,one_mul,pow_two,mul_assoc,map_mul] at h'
    exact (mul_lt_mul_iff_right₀ hm).mp (by rw [mul_one];exact h')
  have ha'' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha')
  have hb'' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb')
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hor⟩ := hc'
  rcases hor with ⟨_,_,_,_,hg,_,hscale,_⟩ | ⟨_,_,_,_,hf',_,_,hscale⟩
  · have hg₀ : V (d.μ*u.g)=V d.B := by
      have hh := (residue_unit V i hi hv _).mp hg
      have hr : i (d.y 1)=d.μ*u.g/d.B := hy 1
      rwa [hr,map_div₀,div_eq_one_iff_eq hb''.ne'] at hh
    have hu := terminal_lift_u V d.μ d.μ d.B B z.x z.u secondFiniteShiftedB u.g u.r d₀ d₁ d₂
      hTwo h16 hb'' hsm le_rfl hX hXδ.le hβ hg₀ htight.2 hμB' hd₀ hd₁ hd₂ hrow'
    have hf₀ : V z.f<V d.A := by
      change V ((d.μ*z.f)*(d.μ*u.g))<V d.μ*(V d.A*V d.B) at hfg
      rw [map_mul,hg₀,map_mul,mul_assoc] at hfg
      exact (mul_lt_mul_iff_left₀ hb'').mp ((mul_lt_mul_iff_right₀ hm).mp hfg)
    have hv' := terminal_active_low V d.μ d.A A z.x z.u actualSecondShiftedA z.f z.s c₀ c₁ c₂
      hTwo h8 ha'' hm hsm hx (hup hu) hα hf₀ htight.1 hμA hc₁ hc₂ hrow
    rw [he₀,map_mul,hscale] at hv'
    have hz' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)
    have hlt : V d.A<V trueParam :=
      hscale.trans_lt (mul_lt_of_lt_one_left hz' hsm)
    exact Or.inl ⟨(mul_lt_mul_iff_right₀ hm).mp hv',hα.trans_lt hlt,hf₀.trans hlt⟩
  have hf₀ : V (d.μ*z.f)=V d.A := by
    have hh := (residue_unit V i hi hv _).mp hf'
    have hr : i (d.w 1)=d.μ*z.f/d.A := hw 1
    rwa [hr,map_div₀,div_eq_one_iff_eq ha''.ne'] at hh
  have hu := terminal_lift_u V d.μ d.μ d.A A z.x z.u actualSecondShiftedA z.f z.s c₀ c₁ c₂
    hTwo h16 ha'' hsm le_rfl hX hXδ.le hα hf₀ htight.1 hμA hc₀ hc₁ hc₂ hrow
  have hg₀ : V u.g<V d.B := by
    change V ((d.μ*z.f)*(d.μ*u.g))<V d.μ*(V d.A*V d.B) at hfg
    rw [map_mul,hf₀,map_mul,mul_left_comm (V d.μ)] at hfg
    exact (mul_lt_mul_iff_right₀ hm).mp ((mul_lt_mul_iff_right₀ ha'').mp hfg)
  have hv' := terminal_active_low V d.μ d.B B z.x z.u secondFiniteShiftedB u.g u.r d₀ d₁ d₂
    hTwo h8 hb'' hm hsm hx (hup hu) hβ hg₀ htight.2 hμB' hd₁ hd₂ hrow'
  rw [he₁,map_mul,hscale] at hv'
  have hlt : V d.B<1 := hscale.trans_lt hsm
  exact Or.inr ⟨(mul_lt_mul_iff_right₀ hm).mp (by rw [mul_one];exact hv'),
    hβ.trans_lt hlt,hg₀.trans hlt⟩

#print axioms second_terminal_third

end
end MultiplicationBudget.BReflection.Semilinear

