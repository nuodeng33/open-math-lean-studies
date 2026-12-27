import SecondFiniteProjectedData
import SecondFiniteOriginalResidueLabels
import SecondFiniteActualChartScales

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

/-- Literal physical scale-monomial evaluation determines its normalized
scalar uniquely. The four colors use exactly the prescribed two scales. -/
theorem finiteScaleMonomial_scalar {K Γ:Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V:Valuation K Γ) (A B:K) (j:ℕ) (u:V.valuationSubring) (z:K)
    (h:finiteDualScaleMap (eval₂RingHom V.valuationSubring.toSubring.subtype A) B
      (finiteScaleMonomial j u)=(if j%2=0 then TrivSqZeroExt.inl z else TrivSqZeroExt.inr z)):
    (if j%2=0 then 1 else B)*(if j/2%2=0 then 1 else A)*(u:K)=z:=by
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h0|h1|h2|h3
  · have hp:j%2=0:=by omega
    have hq:j/2%2=0:=by omega
    rw [finiteScaleMonomial,h0,ite_eq_left hp] at h
    have H:=congrArg TrivSqZeroExt.fst h
    change (C u).eval₂ V.valuationSubring.toSubring.subtype A=z at H
    rw [eval₂_C] at H
    change (u:K)=z at H
    simpa only [hp,hq,ite_true,one_mul] using H
  · have hp:j%2≠0:=by omega
    have hq:j/2%2=0:=by omega
    rw [finiteScaleMonomial,h1,ite_eq_right hp] at h
    have H:=congrArg TrivSqZeroExt.snd h
    change B*(C u).eval₂ V.valuationSubring.toSubring.subtype A=z at H
    rw [eval₂_C] at H
    change B*(u:K)=z at H
    simpa only [hp,hq,ite_false,ite_true,mul_one] using H
  · have hp:j%2=0:=by omega
    have hq:j/2%2≠0:=by omega
    rw [finiteScaleMonomial,h2,ite_eq_left hp] at h
    have H:=congrArg TrivSqZeroExt.fst h
    change (C u*X).eval₂ V.valuationSubring.toSubring.subtype A=z at H
    rw [eval₂_mul,eval₂_C,eval₂_X] at H
    change (u:K)*A=z at H
    simpa only [hp,hq,ite_true,ite_false,one_mul,mul_comm A (u:K)] using H
  · have hp:j%2≠0:=by omega
    have hq:j/2%2≠0:=by omega
    rw [finiteScaleMonomial,h3,ite_eq_right hp] at h
    have H:=congrArg TrivSqZeroExt.snd h
    change B*(C u*X).eval₂ V.valuationSubring.toSubring.subtype A=z at H
    rw [eval₂_mul,eval₂_C,eval₂_X] at H
    change B*((u:K)*A)=z at H
    rw [ite_eq_right hp,ite_eq_right hq]
    linear_combination H

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

/-- Literal actual original target normalization. Each independent label is
multiplied by its own true direction ratios (lambda/A and 1/B). This
removes any ambiguity from the scale-lift witnesses. -/
theorem secondFinite_actual_label_projection (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (j:Fin 31) (u:SecondFiniteInteger q)
    (h:finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val u)=secondDualTargetLabels secondOriginalTargetLabels j):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    let I:=SecondFiniteInteger q
    let α:I:=⟨trueParam/A,by change V (trueParam/A)≤1;rw [map_div₀];exact div_le_one_of_le₀ hLam zero_le⟩
    let β:I:=⟨1/B,by change V (1/B)≤1;rw [map_div₀,map_one];exact div_le_one_of_le₀ hB zero_le⟩
    let ρ:=IsLocalRing.residue I
    ρ u=(ρ β)^(j.val%2)*(ρ α)^(j.val/2%2)*secondFiniteResidueConstants q (vars 31 j):=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let α:I:=⟨trueParam/A,by change V (trueParam/A)≤1;rw [map_div₀];exact div_le_one_of_le₀ hLam zero_le⟩
  let β:I:=⟨1/B,by change V (1/B)≤1;rw [map_div₀,map_one];exact div_le_one_of_le₀ hB zero_le⟩
  let ρ:=IsLocalRing.residue I
  have hscalar:=finiteScaleMonomial_scalar V A B j.val u (secondOriginalTargetLabels j) h
  have htarget:secondOriginalTargetLabels j=trueParam^(j.val/2%2)*trueLabels familyTwo familyTwo_injective j:=by
    unfold secondOriginalTargetLabels scale dst₂
    exact mul_comm _ _
  rw [htarget] at hscalar
  have hu:u=β^(j.val%2)*α^(j.val/2%2)*secondFiniteTargetUnit q j:=by
    apply Subtype.ext
    change (u:PencilSource)=(1/B)^(j.val%2)*(trueParam/A)^(j.val/2%2)*trueLabels familyTwo familyTwo_injective j
    have h0:j.val%2=0∨j.val%2=1:=by omega
    have h1:j.val/2%2=0∨j.val/2%2=1:=by omega
    rcases h0 with hp|hp <;> rcases h1 with hq|hq <;>
      simp only [hp,hq,ite_true,ite_false,one_ne_zero,pow_zero,pow_one,one_mul,mul_one] at hscalar ⊢ <;>
      (try field_simp [hA0,hB0]) <;> linear_combination hscalar
  rw [hu,map_mul,map_mul,map_pow,map_pow,secondFiniteTargetUnit_residue]

/-- On the actual selected maximizing direction charts, each label ratio
is exactly zero or one in residue. The active label is never assumed
independent after multiplying by an arbitrary scalar. -/
theorem secondFinite_actual_label_ratios (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (hAc:A=trueParam∨(actualSecondHeightOne q).valuation PencilSource trueParam<
      (actualSecondHeightOne q).valuation PencilSource A)
    (hBc:B=1∨1<(actualSecondHeightOne q).valuation PencilSource B):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    let I:=SecondFiniteInteger q
    let α:I:=⟨trueParam/A,by change V (trueParam/A)≤1;rw [map_div₀];exact div_le_one_of_le₀ hLam zero_le⟩
    let β:I:=⟨1/B,by change V (1/B)≤1;rw [map_div₀,map_one];exact div_le_one_of_le₀ hB zero_le⟩
    let ρ:=IsLocalRing.residue I
    (A=trueParam ∧ ρ α=1 ∨ (actualSecondHeightOne q).valuation PencilSource trueParam<
      (actualSecondHeightOne q).valuation PencilSource A ∧ ρ α=0) ∧
    (B=1 ∧ ρ β=1 ∨ 1<(actualSecondHeightOne q).valuation PencilSource B ∧ ρ β=0):=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let α:I:=⟨trueParam/A,by change V (trueParam/A)≤1;rw [map_div₀];exact div_le_one_of_le₀ hLam zero_le⟩
  let β:I:=⟨1/B,by change V (1/B)≤1;rw [map_div₀,map_one];exact div_le_one_of_le₀ hB zero_le⟩
  let ρ:=IsLocalRing.residue I
  have hsmall (u:I) (hu:V (u:PencilSource)<1):ρ u=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((V.mem_maximalIdeal_iff).2 hu)
  constructor
  · rcases hAc with he|hv
    · left
      refine ⟨he,?_⟩
      have ha:α=1:=by apply Subtype.ext;change trueParam/A=1;rw [←he,div_self hA0]
      change ρ α=1
      rw [ha,map_one]
    · right
      refine ⟨hv,hsmall α ?_⟩
      change V (trueParam/A)<1
      rw [map_div₀]
      exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).2 hA0))).mpr hv
  · rcases hBc with he|hv
    · left
      refine ⟨he,?_⟩
      have hb:β=1:=by apply Subtype.ext;change (1:PencilSource)/B=1;rw [he,div_one]
      change ρ β=1
      rw [hb,map_one]
    · right
      refine ⟨hv,hsmall β ?_⟩
      change V (1/B)<1
      rw [map_div₀,map_one]
      exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).2 hB0))).mpr hv

#print axioms finiteScaleMonomial_scalar
#print axioms secondFinite_actual_label_projection
#print axioms secondFinite_actual_label_ratios
end
end MultiplicationBudget.BReflection.Semilinear
