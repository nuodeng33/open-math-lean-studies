import SecondPoleLinkDeepDelta

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1200000
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem deep_pure_low (t c a s f O L D X P R : F) (M : Γ)
    (ht : 1<v t) (hc : v t^2<v c) (hs : v s≤M)
    (ho : v O≤M) (hl : v L≤M) (hd : v D≤M) (hx : v X≤M)
    (hp : v (P-R)≤v (t^2/c)*M)
    (h : 0=O+t*L+t^2*D-t^3*(8*a+3*(s/t))-c*P-2*c*t*f+2*t^2*X) :
    v (R+2*t*f-t*(t^2/c)*(-8*a))≤v (t^2/c)*M := by
  have ht0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have hd' : v (D-3*s+2*X)≤M := by
    refine v.map_add_le (v.map_sub_le hd ?_) ?_
    · rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 3)).trans hs
    rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 2)).trans hx
  have he : v (-(P-R))≤v (t^2/c)*M := by rw [v.map_neg];exact hp
  exact deep_low v t c O L (D-3*s+2*X) R (-8*a) f (-(P-R)) M ht hc ho hl hd' he
    (by linear_combination (norm := (field_simp;ring)) h)

#print axioms deep_pure_low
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


theorem second_deep_pure_low (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let v := secondV q
    let R := secondPureIntercept
    let δ := z.t^2/z.c
    v ((R.coeff 6).fst+2*z.t*z.f-z.t*δ*(-8*actualSecondShiftedA))≤v δ*v A ∧
    v ((R.coeff 5).snd+2*z.t*u.g-z.t*δ*(-8*secondFiniteShiftedB))≤v δ*v B := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let R := secondPureIntercept
  obtain ⟨h6,h5,_⟩ := second_deep_cut_delta q A B F hd ht hc
  constructor
  · obtain ⟨o,l,d,k,ho,hl,hd',hk,h⟩ := second_deep_pair_read q A B F hd ht hc 6 (by decide)
    exact deep_pure_low v z.t z.c actualSecondShiftedA z.s z.f o l d k (deepCut 6).fst
      (R.coeff 6).fst _ ht hc F.s ho hl hd' hk (by rw [h6,sub_self,map_zero];exact zero_le) h
  obtain ⟨o,l,d,k,ho,hl,hd',hk,h⟩ := second_deep_pair_read q A B F hd ht hc 5 (by decide)
  exact deep_pure_low v z.t z.c secondFiniteShiftedB u.r u.g o l d k (deepCut 5).snd
    (R.coeff 5).snd _ ht hc F.r ho hl hd' hk h5 h

#print axioms second_deep_pure_low


end
end MultiplicationBudget.BReflection.Semilinear

