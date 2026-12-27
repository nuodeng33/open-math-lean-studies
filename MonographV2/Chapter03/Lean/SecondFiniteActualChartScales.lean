import SecondFiniteActualScaleInputs

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

/-- Actual normalized direction charts: if the original label factor is
nonzero in residue, choose its own scale, giving label factor 1 exactly.
Otherwise choose a literal nonzero maximizing slot and retain its value
as a chart pivot. The bounds are the original true shifted maxima, not
an arbitrary pair of dominating valuations. -/
theorem secondFinite_actual_chart_scales (q:SecondActualPrime)
    (hq:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤1):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    ∃ A B:PencilSource,A≠0 ∧ B≠0 ∧ V A<1 ∧ V trueParam≤V A ∧ 1≤V B ∧
      (A=trueParam∨(V trueParam<V A ∧ A∈secondFiniteSmallDirection)) ∧
      (B=1∨(1<V B ∧ B∈secondFiniteOtherDirection)) ∧
      (∀ x∈secondFiniteSmallDirection,V x≤V A) ∧
      (∀ x∈secondFiniteOtherDirection,V x≤V B) ∧
      V secondOriginalEvenRow.a≤V A ∧ V secondOriginalOddRow.b≤V B ∧
      V secondOriginalEvenRow.f≤V A ∧ V secondOriginalOddRow.g≤V B ∧
      V secondOriginalEvenRow.s≤V A ∧ V secondOriginalOddRow.r≤V B:=by
  classical
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  have hparam:trueParam≠0:=by
    unfold trueParam
    intro h
    exact X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  obtain ⟨A0,hA0mem,hA00,hAl,hAm⟩:=
    exists_realizing_value_max V trueParam hparam secondFiniteSmallDirection
  obtain ⟨B0,hB0mem,hB00,hBl,hBm⟩:=
    exists_realizing_value_max V 1 one_ne_zero secondFiniteOtherDirection
  have hsmall0:V A0<1:=by
    simp [secondFiniteSmallDirection] at hA0mem
    rcases hA0mem with h|h|h|h
    · rw [h]; exact secondAdic_trueParam_small q
    · rw [h]; exact actualSecondShiftedA_small q hq ha
    · rw [h]; exact (actualSecondHigh_a_f_small q hq ha hf).2
    · rw [h]; exact actualSecond_s_small q hq hs
  have hBl':1≤V B0:=by simpa only [map_one] using hBl
  let A:=if V trueParam=V A0 then trueParam else A0
  let B:=if V B0=1 then 1 else B0
  have hAval:V A=V A0:=by unfold A;split_ifs with h;exact h;rfl
  have hBval:V B=V B0:=by
    unfold B;split_ifs with h
    · rw [map_one,h]
    · rfl
  have hA0:A≠0:=by unfold A;split_ifs <;> assumption
  have hB0:B≠0:=by unfold B;split_ifs;exact one_ne_zero;exact hB00
  have hAchart:A=trueParam∨(V trueParam<V A ∧ A∈secondFiniteSmallDirection):=by
    by_cases h:V trueParam=V A0
    · exact Or.inl (ite_eq_left h)
    · right
      rw [show A=A0 from ite_eq_right h]
      refine ⟨lt_of_le_of_ne hAl h,?_⟩
      rcases hA0mem with he|he
      · exact False.elim (h (congrArg V he.symm))
      · exact he
  have hBchart:B=1∨(1<V B ∧ B∈secondFiniteOtherDirection):=by
    by_cases h:V B0=1
    · exact Or.inl (ite_eq_left h)
    · right
      rw [show B=B0 from ite_eq_right h]
      refine ⟨lt_of_le_of_ne hBl' (Ne.symm h),?_⟩
      rcases hB0mem with he|he
      · exact False.elim (h (by rw [he,map_one]))
      · exact he
  have hA:V A<1:=by rw [hAval];exact hsmall0
  have hLam:V trueParam≤V A:=by rw [hAval];exact hAl
  have hB:1≤V B:=by rw [hBval];exact hBl'
  have hsmall (x:PencilSource) (hx:x∈secondFiniteSmallDirection):V x≤V A:=by rw [hAval];exact hAm x hx
  have hother (x:PencilSource) (hx:x∈secondFiniteOtherDirection):V x≤V B:=by rw [hBval];exact hBm x hx
  have hshiftA:V actualSecondShiftedA≤V A:=hsmall _ (by simp [secondFiniteSmallDirection])
  have hshiftB:V secondFiniteShiftedB≤V B:=hother _ (by simp [secondFiniteOtherDirection])
  have hy:V (secondOriginalTargetLabels (30:Fin 31))≤V A:=by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact hLam
  have hw:V (secondOriginalTargetLabels (29:Fin 31))≤V B:=by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
    exact hB
  have hrat:V (algebraMap ℚ PencilSource (3/8))≤1:=by
    rw [←MultiplicationBudget.BRowBridge.map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have hyprod:V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels (30:Fin 31))≤V A:=by
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul hrat hy zero_le zero_le
  have hwprod:V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels (29:Fin 31))≤V B:=by
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul hrat hw zero_le zero_le
  have ha':V secondOriginalEvenRow.a≤V A:=by
    have H:=V.map_add_le hshiftA hyprod
    have I:actualSecondShiftedA+algebraMap ℚ PencilSource (3/8)*
      secondOriginalTargetLabels (30:Fin 31)=secondOriginalEvenRow.a:=by
      unfold actualSecondShiftedA;exact sub_add_cancel _ _
    rwa [I] at H
  have hb':V secondOriginalOddRow.b≤V B:=by
    have H:=V.map_add_le hshiftB hwprod
    have I:secondFiniteShiftedB+algebraMap ℚ PencilSource (3/8)*
      secondOriginalTargetLabels (29:Fin 31)=secondOriginalOddRow.b:=by
      unfold secondFiniteShiftedB;exact sub_add_cancel _ _
    rwa [I] at H
  exact ⟨A,B,hA0,hB0,hA,hLam,hB,hAchart,hBchart,hsmall,hother,ha',hb',
    hsmall _ (by simp [secondFiniteSmallDirection]),hother _ (by simp [secondFiniteOtherDirection]),
    hsmall _ (by simp [secondFiniteSmallDirection]),hother _ (by simp [secondFiniteOtherDirection])⟩

#print axioms secondFinite_actual_chart_scales
end
end MultiplicationBudget.BReflection.Semilinear
