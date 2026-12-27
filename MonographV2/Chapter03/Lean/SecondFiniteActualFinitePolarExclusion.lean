import SecondFiniteActualPolarBundle
import SecondFinitePriorityScales
import SecondFiniteNeitherLostRankConsumer
import SecondFiniteActualRetainedPoles
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

/-- Actual original second reflection, finite t,c: if the original even
high slots are integral and x or u is polar, none of the four direction
retention patterns admits a genuine original good prime. -/
theorem secondFinite_actual_finite_polar_excluded (q:SecondActualPrime)
    (hq:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤1)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤1)
    (ht:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.t≤1)
    (hc:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.c≤1)
    (hp:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x∨
      1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.u):False:=by
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  obtain ⟨A,B,hA0,hB0,hAs,hAl,hBl,hAch,hBch,haa,hbb,hff,hgg,hss,hrr⟩:=
    secondFinite_actual_priority_scales q hq ha hf hs
  have lostA (hne:A≠trueParam): V trueParam<V A ∧
    (A=actualSecondShiftedA∨(A=secondOriginalEvenRow.f∧V actualSecondShiftedA<V A)∨
     (A=secondOriginalEvenRow.s∧V actualSecondShiftedA<V A∧V secondOriginalEvenRow.f<V A)):=by
    rcases hAch.resolve_left hne with ⟨h,hv⟩|⟨h,hv,hp⟩|⟨h,hv,hp,hf'⟩
    · exact ⟨hv,Or.inl h⟩
    · exact ⟨hv,Or.inr (Or.inl ⟨h,hp⟩)⟩
    · exact ⟨hv,Or.inr (Or.inr ⟨h,hp,hf'⟩)⟩
  have lostB (hne:B≠1): 1<V B ∧
    (B=secondFiniteShiftedB∨(B=secondOriginalOddRow.g∧V secondFiniteShiftedB<V B)∨
     (B=secondOriginalOddRow.r∧V secondFiniteShiftedB<V B∧V secondOriginalOddRow.g<V B)):=by
    rcases hBch.resolve_left hne with ⟨h,hv⟩|⟨h,hv,hp⟩|⟨h,hv,hp,hg'⟩
    · exact ⟨hv,Or.inl h⟩
    · exact ⟨hv,Or.inr (Or.inl ⟨h,hp⟩)⟩
    · exact ⟨hv,Or.inr (Or.inr ⟨h,hp,hg'⟩)⟩
  by_cases hAkeep:A=trueParam
  · by_cases hBkeep:B=1
    · exact secondFinite_actual_retained_poles_excluded q
        (by rwa [hAkeep] at haa)
        (by rwa [hBkeep,map_one] at hbb) hd
        (by rwa [hAkeep] at hff)
        (by rwa [hBkeep,map_one] at hgg)
        (by rwa [hAkeep] at hss)
        (by rwa [hBkeep,map_one] at hrr) ht hc hp
    · obtain ⟨hBst,hBpriority⟩:=lostB hBkeep
      obtain ⟨z,hz⟩:=secondFinite_actual_polar_bundle q A B hA0 hB0 hAs hAl hBl true false hAkeep hBst
        (by intro h; contradiction) (fun _=>hBpriority) haa hbb hd hff hgg hss hrr ht hc hp
      exact secondFinite_other_lost_rank_excluded z hz.ai (hz.priorityB rfl) hz.polar hz.lo3 hz.lo4 hz.lo5 hz.lo6 hz.lo7 hz.lo8 hz.lo9
  · obtain ⟨hAst,hApriority⟩:=lostA hAkeep
    by_cases hBkeep:B=1
    · obtain ⟨z,hz⟩:=secondFinite_actual_polar_bundle q A B hA0 hB0 hAs hAl hBl false true hAst hBkeep
        (fun _=>hApriority) (by intro h; contradiction) haa hbb hd hff hgg hss hrr ht hc hp
      exact secondFinite_one_lost_rank_excluded z hz.ai (hz.priorityA rfl) hz.polar hz.lo3 hz.lo4 hz.lo5 hz.lo6 hz.lo7 hz.lo8 hz.lo9
    · obtain ⟨hBst,hBpriority⟩:=lostB hBkeep
      obtain ⟨z,hz⟩:=secondFinite_actual_polar_bundle q A B hA0 hB0 hAs hAl hBl false false hAst hBst
        (fun _=>hApriority) (fun _=>hBpriority) haa hbb hd hff hgg hss hrr ht hc hp
      exact secondFinite_neither_lost_rank_excluded z hz.ai (hz.priorityA rfl) (hz.priorityB rfl) hz.polar hz.lo3 hz.lo4 hz.lo5 hz.lo6 hz.lo7 hz.lo8 hz.lo9

#print axioms secondFinite_actual_finite_polar_excluded
end
end MultiplicationBudget.BReflection.Semilinear
