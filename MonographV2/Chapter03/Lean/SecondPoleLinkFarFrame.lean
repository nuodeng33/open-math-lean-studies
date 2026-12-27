import SecondPoleLinkFarBounds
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

structure SecondTopFrame (q : SecondActualPrime) (A B : PencilSource) : Prop where
  pos : 0<secondV q A
  small : secondV q A<1
  big : 1≤secondV q B
  param : secondV q trueParam≤secondV q A
  a : secondV q secondOriginalEvenRow.a≤secondV q A
  b : secondV q secondOriginalOddRow.b≤secondV q B
  f : secondV q secondOriginalEvenRow.f≤secondV q A
  g : secondV q secondOriginalOddRow.g≤secondV q B
  alpha : secondV q actualSecondShiftedA≤secondV q A
  beta : secondV q secondFiniteShiftedB≤secondV q B
  s : secondV q secondOriginalEvenRow.s≤secondV q A
  r : secondV q secondOriginalOddRow.r≤secondV q B
  eta : secondV q (secondOriginalEvenRow.x*secondFiniteActualH.snd)<secondV q A*secondV q B

structure SecondFarFrame (q : SecondActualPrime) (A B : PencilSource) : Prop where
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
  s : secondV q secondOriginalEvenRow.s≤secondV q A
  r : secondV q secondOriginalOddRow.r≤secondV q B
  scaledS : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2*secondOriginalEvenRow.s)≤secondV q A
  scaledR : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2*secondOriginalOddRow.r)≤secondV q B
  eta : secondV q (secondOriginalEvenRow.x*secondFiniteActualH.snd)<secondV q A*secondV q B
  scaledEta : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2*
    (secondOriginalEvenRow.x*secondFiniteActualH.snd))<secondV q A*secondV q B
  fifth : secondV q (2*(secondOriginalEvenRow.c/secondOriginalEvenRow.t^2)*secondOriginalEvenRow.s-
    secondOriginalEvenRow.f)<secondV q A
  sixth : secondV q (2*(secondOriginalEvenRow.c/secondOriginalEvenRow.t^2)*secondOriginalOddRow.r-
    secondOriginalOddRow.g)<secondV q B
  eighth : secondV q (8*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)*actualSecondShiftedA+
    2*secondOriginalEvenRow.f)<secondV q A
  ninth : secondV q (8*(secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)*secondFiniteShiftedB+
    2*secondOriginalOddRow.g)<secondV q B

theorem SecondFarFrame.bounds {q : SecondActualPrime} {A B : PencilSource}
    (F : SecondFarFrame q A B) : SecondTopFrame q A B :=
  ⟨F.pos,F.small,F.big,F.param,F.a,F.b,F.f,F.g,F.alpha,F.beta,F.s,F.r,F.eta⟩

#print axioms SecondTopFrame
#print axioms SecondFarFrame.bounds

theorem second_far_exists (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2≤secondV q secondOriginalEvenRow.c)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t) :
    ∃ A B, SecondFarFrame q A B := by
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
  let σ := z.c/z.t^2
  have h2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have ht' := zero_lt_one.trans ht
  have htc := (show V z.t<V z.t^2 by rw [pow_two];exact lt_mul_of_one_lt_left ht' ht).trans_le hc
  have hσ : 1≤V σ := by
    rw [show σ=z.c/z.t^2 from rfl,map_div₀,map_pow]
    exact (one_le_div₀ (pow_pos ht' 2)).mpr hc
  have hF := second_fifth_tight q ha hd hf ht htc hs
  have hS' : V (σ*z.s)≤V A := hF.1.trans hA.ge
  have hS : V z.s≤V A := by
    rw [map_mul] at hS'
    exact (le_mul_of_one_le_left zero_le hσ).trans hS'
  obtain ⟨o,l,k,w,p,v,H,ho,hl,hk,hw,hp',hv,_,hH,hbound,hh⟩ :=
    second_sixth_coefficients q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  have hr := (far_six V z.t z.c z.s u.r u.g o l k w p v H _
    h2 ht hc hbp (hS.trans hA'.le) h₆ ho hl hk hw hp' hv (hH hA') hh).1
  obtain ⟨x,y,e,hx,hy,hξ,hrow⟩ := second_actual_fourth q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  have h₀ := (secondFinite_actual_high_bounds q A B hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆).1
  have he := far_eta_scaled V z.t z.c z.s u.r x y secondFiniteActualH0.snd e _ _
    h2 ht hA'.le (mul_pos hp hbp) hS hr hx hy h₀ hrow
  have hη : V (σ*(z.x*secondFiniteActualH.snd))<V A*V B := by
    rw [hξ,mul_left_comm,map_mul,h3,one_mul]
    exact he
  have hη' : V (z.x*secondFiniteActualH.snd)<V A*V B := by
    rw [map_mul] at hη
    exact (le_mul_of_one_le_left zero_le hσ).trans_lt hη
  have hH' : V (σ*H)<V B := by
    rw [map_mul]
    rw [map_mul] at hη
    exact ((mul_le_mul_of_nonneg_left hbound zero_le).trans_lt hη).trans_le
      (mul_le_of_le_one_left zero_le hA'.le)
  obtain ⟨hR,hG⟩ := far_tight V z.t z.c z.s u.r u.g o l k w p v H _
    h2 ht hbp (hS.trans hA'.le) hr h₆ ho hl hk hw hp' hv hH' hh
  have pair := second_pair_coefficients q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆ ht htc hS' hR
  refine ⟨A,B,hp,hA',h₂,hA,hB,h₁,h₃,h₅,h₄,h₆,hα,hβ,hS,hr,hS',hR,hη',hη,
    hF.2.trans_le hA.ge,hG,?_,?_⟩
  · obtain ⟨o,l,d,p,h,ho,hl,hd',hp',hh,he⟩ := pair 6 (by decide)
    exact far_pair V z.t z.c actualSecondShiftedA z.f z.s o l d p h _
      h2 h3 ht hc hp hS ho hl hd' hp' hh he
  obtain ⟨o,l,d,p,h,ho,hl,hd',hp',hh,he⟩ := pair 5 (by decide)
  exact far_pair V z.t z.c secondFiniteShiftedB u.g u.r o l d p h _
    h2 h3 ht hc hbp hr ho hl hd' hp' hh he

#print axioms SecondFarFrame
#print axioms second_far_exists

end
end MultiplicationBudget.BReflection.Semilinear

