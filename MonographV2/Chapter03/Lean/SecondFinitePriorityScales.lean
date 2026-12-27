import SecondFiniteActualChartScales

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- Pick the earliest maximizing actual slot. All strict prior inequalities
are preserved, allowing the original pure-s / f / a charts to be selected
without artificially assuming their pivot is maximal. -/
theorem secondFinite_priority_max {K Γ:Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V:Valuation K Γ) (a b c d m:K) (hm:m≠0)
    (ha:V a≤V m) (hb:V b≤V m) (hc:V c≤V m) (_hd:V d≤V m)
    (hmem:m=a∨m=b∨m=c∨m=d):
    ∃ u:K,u≠0 ∧ V u=V m ∧
      (u=a∨(u=b∧V a<V u)∨(u=c∧V a<V u∧V b<V u)∨(u=d∧V a<V u∧V b<V u∧V c<V u)):=by
  have hne (u:K) (h:V u=V m):u≠0:=by
    exact (_root_.map_ne_zero V).1 (h.symm ▸ (_root_.map_ne_zero V).2 hm)
  by_cases h0:V a=V m
  · exact ⟨a,hne a h0,h0,Or.inl rfl⟩
  have h0':V a<V m:=lt_of_le_of_ne ha h0
  by_cases h1:V b=V m
  · exact ⟨b,hne b h1,h1,Or.inr (Or.inl ⟨rfl,by rwa [h1]⟩)⟩
  have h1':V b<V m:=lt_of_le_of_ne hb h1
  by_cases h2:V c=V m
  · exact ⟨c,hne c h2,h2,Or.inr (Or.inr (Or.inl ⟨rfl,by rwa [h2],by rwa [h2]⟩))⟩
  have h2':V c<V m:=lt_of_le_of_ne hc h2
  have h3:m=d:=by
    rcases hmem with h|h|h|h
    · exact False.elim (h0 (congrArg V h.symm))
    · exact False.elim (h1 (congrArg V h.symm))
    · exact False.elim (h2 (congrArg V h.symm))
    · exact h
  have h3':V d=V m:=congrArg V h3.symm
  exact ⟨d,hne d h3',h3',Or.inr (Or.inr (Or.inr ⟨rfl,by rwa [h3'],by rwa [h3'],by rwa [h3']⟩))⟩

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

theorem secondFinite_actual_priority_scales (q:SecondActualPrime)
    (hq:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤1):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    ∃ A B:PencilSource,A≠0 ∧ B≠0 ∧ V A<1 ∧ V trueParam≤V A ∧ 1≤V B ∧
      (A=trueParam ∨
        (A=actualSecondShiftedA ∧ V trueParam<V A) ∨
        (A=secondOriginalEvenRow.f ∧ V trueParam<V A ∧ V actualSecondShiftedA<V A) ∨
        (A=secondOriginalEvenRow.s ∧ V trueParam<V A ∧ V actualSecondShiftedA<V A ∧ V secondOriginalEvenRow.f<V A)) ∧
      (B=1 ∨
        (B=secondFiniteShiftedB ∧ 1<V B) ∨
        (B=secondOriginalOddRow.g ∧ 1<V B ∧ V secondFiniteShiftedB<V B) ∨
        (B=secondOriginalOddRow.r ∧ 1<V B ∧ V secondFiniteShiftedB<V B ∧ V secondOriginalOddRow.g<V B)) ∧
      V secondOriginalEvenRow.a≤V A ∧ V secondOriginalOddRow.b≤V B ∧
      V secondOriginalEvenRow.f≤V A ∧ V secondOriginalOddRow.g≤V B ∧
      V secondOriginalEvenRow.s≤V A ∧ V secondOriginalOddRow.r≤V B:=by
  classical
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  obtain ⟨A0,B0,hA0,hB0,hAs,hAl,hBl,hAch,hBch,hAdom,hBdom,haa,hbb,hff,hgg,hss,hrr⟩:=
    secondFinite_actual_chart_scales q hq ha hf hs
  have hAm:A0=trueParam∨A0=actualSecondShiftedA∨A0=secondOriginalEvenRow.f∨A0=secondOriginalEvenRow.s:=by
    rcases hAch with h|⟨_,h⟩
    · exact Or.inl h
    · right
      simpa [secondFiniteSmallDirection] using h
  have hBm:B0=(1:PencilSource)∨B0=secondFiniteShiftedB∨B0=secondOriginalOddRow.g∨B0=secondOriginalOddRow.r:=by
    rcases hBch with h|⟨_,h⟩
    · exact Or.inl h
    · right
      simpa [secondFiniteOtherDirection] using h
  obtain ⟨A,hAn,hAv,hAp⟩:=secondFinite_priority_max V trueParam actualSecondShiftedA secondOriginalEvenRow.f secondOriginalEvenRow.s A0
    hA0 hAl (hAdom _ (by simp [secondFiniteSmallDirection])) hff hss hAm
  obtain ⟨B,hBn,hBv,hBp⟩:=secondFinite_priority_max V 1 secondFiniteShiftedB secondOriginalOddRow.g secondOriginalOddRow.r B0
    hB0 (by simpa only [map_one] using hBl) (hBdom _ (by simp [secondFiniteOtherDirection])) hgg hrr hBm
  rw [map_one] at hBp
  exact ⟨A,B,hAn,hBn,by rwa [hAv],by rwa [hAv],by rwa [hBv],hAp,hBp,
    by rwa [hAv],by rwa [hBv],by rwa [hAv],by rwa [hBv],by rwa [hAv],by rwa [hBv]⟩

#print axioms secondFinite_priority_max
#print axioms secondFinite_actual_priority_scales
end
end MultiplicationBudget.BReflection.Semilinear
