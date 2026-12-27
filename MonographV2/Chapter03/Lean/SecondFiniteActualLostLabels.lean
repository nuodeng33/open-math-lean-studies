import SecondFiniteActualLabelProjection
import SecondFiniteLostProjection
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1000000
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

/-- Actual source labels project to the original Boolean mask of the full
31 independent labels; the invisible labels remain independent in the
lifted chart rather than being incorrectly specialized as independent. -/
theorem secondFinite_actual_masked_labels (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤(actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (keepA keepB:Bool)
    (hAc:if keepA then A=trueParam else (actualSecondHeightOne q).valuation PencilSource trueParam<(actualSecondHeightOne q).valuation PencilSource A)
    (hBc:if keepB then B=1 else 1<(actualSecondHeightOne q).valuation PencilSource B)
    (y:Fin 31→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j):
    IsLocalRing.residue (SecondFiniteInteger q)∘y=
      secondLabelMask keepA keepB (secondFiniteResidueConstants q∘vars 31):=by
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let ρ:=IsLocalRing.residue I
  let α:I:=⟨trueParam/A,by change V (trueParam/A)≤1;rw [map_div₀];exact div_le_one_of_le₀ hLam zero_le⟩
  let β:I:=⟨1/B,by change V (1/B)≤1;rw [map_div₀,map_one];exact div_le_one_of_le₀ hB zero_le⟩
  have haR:ρ α=(if keepA then 1 else 0):=by
    cases keepA with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at hAc ⊢
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply (V.mem_maximalIdeal_iff).2
      change V (trueParam/A)<1
      rw [map_div₀]
      exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).2 hA0))).mpr hAc
    | true =>
      simp only [ite_true] at hAc ⊢
      have h:α=1:=by apply Subtype.ext;change trueParam/A=1;rw [←hAc,div_self hA0]
      rw [h,map_one]
  have hbR:ρ β=(if keepB then 1 else 0):=by
    cases keepB with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at hBc ⊢
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply (V.mem_maximalIdeal_iff).2
      change V (1/B)<1
      rw [map_div₀,map_one]
      exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).2 hB0))).mpr hBc
    | true =>
      simp only [ite_true] at hBc ⊢
      have h:β=1:=by apply Subtype.ext;change (1:PencilSource)/B=1;rw [hBc,div_one]
      rw [h,map_one]
  funext j
  have H:=secondFinite_actual_label_projection q A B hA0 hB0 hLam hB j (y j) (hy j)
  change ρ (y j)=(ρ β)^(j.val%2)*(ρ α)^(j.val/2%2)*secondFiniteResidueConstants q (vars 31 j) at H
  rw [haR,hbR] at H
  change ρ (y j)=secondLabelMask keepA keepB (secondFiniteResidueConstants q∘vars 31) j
  cases keepA <;> cases keepB <;> fin_cases j <;>
    simpa [secondLabelMask] using H

#print axioms secondFinite_actual_masked_labels
end
end MultiplicationBudget.BReflection.Semilinear
