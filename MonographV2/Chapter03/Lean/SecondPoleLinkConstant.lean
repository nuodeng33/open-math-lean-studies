import SecondPoleLinkPrime
import SecondFinitePriorityScales
import SecondFiniteActualEtaAll
import SecondFiniteActualConstantPoleBounds
import SecondFiniteActualUPoleResidue
import SecondFiniteActualUPoleTwoCubicsAnyC
import SecondPoleLinkSlope
import SecondPoleLinkLostHigh
import SecondPoleLinkLostTop
import SecondPoleLinkIntercept

/-! At a constant pole, the pure last slot of either direction cannot be
a maximizing pivot. The norms are those of the given prime, including c. -/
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


def secondConstantFrame (q : SecondActualPrime) : Prop :=
  let V := secondV q
  let w := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let η := w.x*secondFiniteActualH.snd
  ∃ A B : PencilSource, A ≠ 0 ∧ B ≠ 0 ∧ V A < 1 ∧ V trueParam ≤ V A ∧ 1 ≤ V B ∧
    (A = trueParam ∨
      (A = actualSecondShiftedA ∧ V trueParam < V A) ∨
      (A = w.f ∧ V trueParam < V A ∧ V actualSecondShiftedA < V A)) ∧
    (B = 1 ∨
      (B = secondFiniteShiftedB ∧ 1 < V B) ∨
      (B = u.g ∧ 1 < V B ∧ V secondFiniteShiftedB < V B)) ∧
    V w.a ≤ V A ∧ V u.b ≤ V B ∧ V w.f ≤ V A ∧ V u.g ≤ V B ∧
    V actualSecondShiftedA ≤ V A ∧ V secondFiniteShiftedB ≤ V B ∧
    V η ≤ V A*V B*V w.c⁻¹ ∧ V w.s ≤ V A*V w.c⁻¹ ∧ V u.r ≤ V B*V w.c⁻¹ ∧
    V η < V A*V B ∧ V w.s < V A ∧ V u.r < V B ∧
    V secondFiniteActualH0.snd < V A*V B ∧
    (V trueParam < V A → 1 < V B → secondLostControl q A B) ∧
    (1 < V w.x → V secondFiniteActualH.snd < V A*V B ∧
      V secondFiniteActualH1.snd < V A*V B) ∧
    (V w.x ≤ 1 → 1 < V w.u →
      V w.f < V A ∧ V u.g < V B ∧ V secondFiniteActualH0.snd < V A*V B ∧
      V secondFiniteActualH1.snd < V A*V B ∧
      ((A = trueParam ∧ (B = 1 ∨ B = secondFiniteShiftedB)) ∨
       (A = actualSecondShiftedA ∧ B = 1)))

theorem second_constant_pivots (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha : secondV q secondOriginalEvenRow.a ≤ 1)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1)
    (hf : secondV q secondOriginalEvenRow.f ≤ 1)
    (hs : secondV q secondOriginalEvenRow.s ≤ 1)
    (ht : secondV q secondOriginalEvenRow.t ≤ 1)
    (hc : 1 < secondV q secondOriginalEvenRow.c) :
    secondConstantFrame q := by
  let V := secondV q
  obtain ⟨A,B,hA,hB,hAs,hParam,hBl,hAc,hBc,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    secondFinite_actual_priority_scales q hq ha hf hs
  have he := secondFinite_actual_eta_bound q A B hA hB hAs.le hParam hBl h₁ h₂ hd h₃ h₄
  obtain ⟨hη,hS,hR⟩ := secondFinite_actual_constant_pole_bounds q A B
    hAs.le hParam hBl h₁ h₂ hd h₃ h₄ h₅ h₆ ht hc he
  have hδ : V secondOriginalEvenRow.c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hc
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA)
  have hk := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB)
  have hS' := hS.trans_lt (mul_lt_of_lt_one_right hp hδ)
  have hR' := hR.trans_lt (mul_lt_of_lt_one_right hk hδ)
  have hη' := hη.trans_lt (mul_lt_of_lt_one_right (mul_pos hp hk) hδ)
  have hM := mul_pos hp hk
  have h6 : V (6:PencilSource)=1 := secondAdic_nat_unit q 6 (by decide)
  have hshift : V actualSecondShiftedA ≤ V A ∧ V secondFiniteShiftedB ≤ V B := by
    have hrat : V (algebraMap ℚ PencilSource (3/8)) ≤ 1 := by
      rw [←MultiplicationBudget.BRowBridge.map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
      exact secondAdic_base_le_one q _
    have hy : V (secondOriginalTargetLabels 30) ≤ V A := by
      rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
      exact hParam
    have hw : V (secondOriginalTargetLabels 29) ≤ V B := by
      rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
      exact hBl
    constructor
    · unfold actualSecondShiftedA
      apply V.map_sub_le h₁
      rw [map_mul]
      simpa only [one_mul] using mul_le_mul hrat hy zero_le zero_le
    unfold secondFiniteShiftedB
    apply V.map_sub_le h₂
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul hrat hw zero_le zero_le
  have hI := second_constant_intercept q A B hA hB hAs.le hParam hBl h₁ h₂ hd h₃ h₄ hS' hR' ht hc hη'
  have hLost (hL : V trueParam<V A) (hV : 1<V B) : secondLostControl q A B :=
    second_lost_high_exclusion q A B hA hB hAs hL hV h₁ h₂ hd h₃ h₄ hI
  refine ⟨A,B,hA,hB,hAs,hParam,hBl,?_,?_,h₁,h₂,h₃,h₄,hshift.1,hshift.2,hη,hS,hR,hη',hS',hR',hI,hLost,?_,?_⟩
  · rcases hAc with h|h|h|⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    exact (hS'.ne (congrArg V h.symm)).elim
  · rcases hBc with h|h|h|⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    exact (hR'.ne (congrArg V h.symm)).elim
  · intro hx
    have h0 := (secondFinite_actual_high_bounds q A B hAs.le hParam hBl h₁ h₂ hd h₃ h₄).1
    exact SecondPole.pole_high V _ _ _ _ _ hM h6 hx hη' h0 secondFiniteActual_high_zero
  intro hx hu
  obtain ⟨hF,hG⟩ := secondFinite_actual_u_pole_two_cubics_any_c q A B hA hB hAs.le hParam hBl
    h₁ h₂ hd h₃ h₄ h₅ h₆ ht hx hu
  have hJ := secondFinite_actual_u_pole_mixed q A B hA hB hAs.le hParam hBl
    h₁ h₂ hd h₃ h₄ h₅ h₆ ht hx hu
  rw [map_div₀,div_lt_one₀ hp] at hF
  rw [map_div₀,div_lt_one₀ hk] at hG
  rw [map_div₀,map_mul,div_lt_one₀ hM] at hJ
  obtain ⟨h₀,h₁'⟩ := SecondPole.pole_middle V _ _ _ _ _ _ _ _ _ _ _ hp hk
    (secondAdic_nat_unit q 4 (by decide)) h6 (secondAdic_nat_unit q 8 (by decide))
    (secondAdic_nat_unit q 24 (by decide)) hx hη' hJ hshift.1 hshift.2 hF hG
    secondFiniteActual_high_zero secondFinite_actual_J8_scalar
  have hAc' : A=trueParam ∨ (A=actualSecondShiftedA ∧ V trueParam<V A) := by
    rcases hAc with h|h|⟨h,_⟩|⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (hF.ne (congrArg V h.symm)).elim
    exact (hS'.ne (congrArg V h.symm)).elim
  have hBc' : B=1 ∨ (B=secondFiniteShiftedB ∧ 1<V B) := by
    rcases hBc with h|h|⟨h,_⟩|⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (hG.ne (congrArg V h.symm)).elim
    exact (hR'.ne (congrArg V h.symm)).elim
  refine ⟨hF,hG,h₀,h₁',?_⟩
  rcases hAc' with h|⟨hAeq,hAParam⟩
  · exact Or.inl ⟨h,hBc'.imp_right And.left⟩
  rcases hBc' with h|⟨hBeq,hBl'⟩
  · exact Or.inr ⟨hAeq,h⟩
  have heq := (hLost hAParam hBl').2 (congrArg V hAeq.symm) (congrArg V hBeq.symm) h₁'
  exact (hF.ne heq.1).elim

/-- In the two-leading-pivot chart the inverse-c estimate controls x itself.
A pole of u would force a retained parameter, which contradicts both strict
priority inequalities. -/
theorem second_lost_top_control (q : SecondActualPrime) (frame : secondConstantFrame q)
    (hc : 1 < secondV q secondOriginalEvenRow.c)
    (ha : secondV q trueParam < secondV q actualSecondShiftedA)
    (hb : 1 < secondV q secondFiniteShiftedB)
    (hf : secondV q secondOriginalEvenRow.f ≤ secondV q actualSecondShiftedA)
    (hg : secondV q secondOriginalOddRow.g ≤ secondV q secondFiniteShiftedB) :
    secondV q secondOriginalEvenRow.x ≤ secondV q secondOriginalEvenRow.c⁻¹ ∧
    secondV q secondOriginalEvenRow.u ≤ 1 := by
  let V := secondV q
  obtain ⟨A,B,hA,hB,_,_,_,hAp,hBp,_,_,_,_,hα,hβ,hη,_,_,_,_,_,_,_,_,hu⟩ := frame
  have hAe : A = actualSecondShiftedA := by
    rcases hAp with h|h|⟨h,_,h'⟩
    · rw [h] at hα
      exact (ha.not_ge hα).elim
    · exact h.1
    rw [h] at h'
    exact (h'.not_ge hf).elim
  have hBe : B = secondFiniteShiftedB := by
    rcases hBp with h|h|⟨h,_,h'⟩
    · rw [h,map_one] at hβ
      exact (hb.not_ge hβ).elim
    · exact h.1
    rw [h] at h'
    exact (h'.not_ge hg).elim
  have hM := mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA))
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB))
  have hH : V secondFiniteActualH.snd = V A*V B := by
    rw [hAe,hBe]
    exact second_shifted_top_norm q (ha.trans_le (le_mul_of_one_le_right zero_le hb.le))
  rw [map_mul,hH,mul_comm (V A*V B)] at hη
  have hx := (mul_le_mul_iff_left₀ hM).mp hη
  have hδ : V secondOriginalEvenRow.c⁻¹ < 1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hc
  refine ⟨hx,le_of_not_gt (fun h => ?_)⟩
  rcases (hu (hx.trans hδ.le) h).2.2.2.2 with ⟨h,_⟩|⟨_,h⟩
  · rw [h] at hα
    exact ha.not_ge hα
  rw [h,map_one] at hβ
  exact hb.not_ge hβ

/-- Express the two-lost alternative without existential scale variables.
The fourth possibility, strict dominance by f and g on both sides, is
excluded by the actual slope at the seventh low slot. -/
theorem second_constant_neither_cases (q : SecondActualPrime) (frame : secondConstantFrame q)
    (hc : 1 < secondV q secondOriginalEvenRow.c) :
    let V := secondV q
    let w := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let α := actualSecondShiftedA
    let β := secondFiniteShiftedB
    V trueParam < max (V α) (V w.f) → 1 < max (V β) (V u.g) →
      (V w.f ≤ V α ∧ V u.g ≤ V β ∧ V w.x ≤ V w.c⁻¹ ∧ V w.u ≤ 1) ∨
      (V α < V w.f ∧ V u.g < V β ∧ (V w.x ≤ 1 → V w.u ≤ 1)) ∨
      (V β < V u.g ∧ V w.f < V α ∧ (V w.x ≤ 1 → V w.u ≤ 1)) := by
  dsimp only
  intro hL hR
  have frame' := frame
  obtain ⟨A,B,_,_,_,_,_,hAp,hBp,_,_,hf,hg,hα,hβ,_,_,_,_,_,_,_,hlost,_,hu⟩ := frame'
  have hL' := hL.trans_le (max_le hα hf)
  have hR' := hR.trans_le (max_le hβ hg)
  have hl := (hlost hL' hR').1
  have hul : secondV q secondOriginalEvenRow.x ≤ 1 → secondV q secondOriginalEvenRow.u ≤ 1 := by
    intro hx
    apply le_of_not_gt
    intro hp
    rcases (hu hx hp).2.2.2.2 with ⟨h,_⟩|⟨_,h⟩
    · rw [h] at hL'
      exact (lt_irrefl _ hL')
    rw [h,map_one] at hR'
    exact (lt_irrefl _ hR')
  rcases hAp with h|⟨h,_⟩|⟨h,_,hh⟩
  · rw [h] at hL'
    exact (lt_irrefl _ hL').elim
  · rw [h] at hL' hf
    rcases hBp with h'|⟨h',_⟩|⟨h',_,hh⟩
    · rw [h',map_one] at hR'
      exact (lt_irrefl _ hR').elim
    · rw [h'] at hR' hg
      exact Or.inl ⟨hf,hg,second_lost_top_control q frame hc hL' hR' hf hg⟩
    have hf' : secondV q secondOriginalEvenRow.f < secondV q actualSecondShiftedA := by
      apply lt_of_le_of_ne hf
      intro he
      have e := hl (he.trans (congrArg (secondV q) h.symm)) (congrArg (secondV q) h'.symm)
      exact hh.ne e.2
    rw [h'] at hh
    exact Or.inr (Or.inr ⟨hh,hf',hul⟩)
  have hg' := lt_of_le_of_ne hg (fun he => hh.ne (hl (congrArg (secondV q) h.symm) he).1)
  rw [h] at hh
  rcases hBp with h'|⟨h',_⟩|⟨h',_⟩
  · rw [h',map_one] at hR'
    exact (lt_irrefl _ hR').elim
  · rw [h'] at hg'
    exact Or.inr (Or.inl ⟨hh,hg',hul⟩)
  exact (hg'.ne (congrArg (secondV q) h'.symm)).elim

#print axioms second_constant_neither_cases
#print axioms second_lost_top_control
#print axioms secondConstantFrame
#print axioms second_constant_pivots

end
end MultiplicationBudget.BReflection.Semilinear

