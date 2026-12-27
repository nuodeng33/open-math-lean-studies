import SecondFiniteActualChart0Exclusion
import SecondFiniteActualInverseResidue
import SecondFiniteChartRetainedInputs

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
  MultiplicationBudget.BReflection.QuarterRank MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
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
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

/-- True second-pencil retained branch with x polar and nonzero projective
v=u/x³. The inverse residue may be zero; hence this includes v=∞. -/
theorem secondFinite_actual_chart1_excluded (q:SecondActualPrime)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤
      (actualSecondHeightOne q).valuation PencilSource trueParam)
    (hb:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.b≤1)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤
      (actualSecondHeightOne q).valuation PencilSource trueParam)
    (hg:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤
      (actualSecondHeightOne q).valuation PencilSource trueParam)
    (hr:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.r≤1)
    (ht:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.t≤1)
    (hc:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.c≤1)
    (hx:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x)
    (hv:1≤(actualSecondHeightOne q).valuation PencilSource (secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)):False:=by
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let A:=trueParam
  let B:PencilSource:=1
  have hA0:A≠0:=by
    unfold A trueParam
    intro h
    exact X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hB0:B≠0:=one_ne_zero
  have hA:V A<1:=secondAdic_trueParam_small q
  have hLam:V trueParam≤V A:=le_rfl
  have hB:1≤V B:=by unfold B;rw [map_one]
  have hb':V secondOriginalOddRow.b≤V B:=by unfold B;rw [map_one];exact hb
  have hg':V secondOriginalOddRow.g≤V B:=by unfold B;rw [map_one];exact hg
  have hr':V secondOriginalOddRow.r≤V B:=by unfold B;rw [map_one];exact hr
  obtain ⟨y,u,hy,hu,hlo⟩:=secondFinite_actual_finite_low_projection q A B hA0 hB0 hA hLam hB ha hb' hd hf hg' hs hr' ht hc
  obtain ⟨hF,hG,hM⟩:=secondFinite_actual_inverse_pole_cubics q A B hA0 hB0 hA.le hLam hB ha hb' hd hf hg' hs hr' ht hx hv
  obtain ⟨h0,h1⟩:=secondFinite_actual_high_bounds q A B hA.le hLam hB ha hb' hd hf hg'
  have h0':V (secondFiniteActualH0.snd/(A*B))≤1:=by rw [map_div₀,map_mul];exact div_le_one_of_le₀ h0 zero_le
  have h1':V (secondFiniteActualH1.snd/(A*B))≤1:=by rw [map_div₀,map_mul];exact div_le_one_of_le₀ h1 zero_le
  obtain ⟨_,hH,hη⟩:=second_finite_pole_eta V secondOriginalEvenRow.x secondFiniteActualH.snd
    secondFiniteActualH0.snd secondFiniteActualH1.snd (A*B) (mul_ne_zero hA0 hB0) hx
    (secondAdic_nat_unit q 6 (by decide)).le h0' h1' secondFiniteActual_high_zero
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ:=IsLocalRing.residue I
  let R:I:=⟨(secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)⁻¹,by
    change V ((secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)⁻¹)≤1
    rw [map_inv₀];exact inv_le_one_of_one_le₀ hv⟩
  obtain ⟨hf0,hg0,hH0,hη0,hm0⟩:=secondFinite_actual_inverse_residue q A B hA0 hB0 hA hH hη y u hy hu R hF hG hM
  let z:ℕ→E:=biChartAssignment (ρ∘y) (ρ∘u) 0 (ρ R)
  have hlabels:biScalarLabels z=ρ∘y:=biChartAssignment_labels _ _ _ _
  have hfields:biScalarFields z=ρ∘u:=biChartAssignment_fields _ _ _ _
  have hAI:AlgebraicIndependent ℚ (biScalarLabels z):=by
    rw [hlabels,secondFinite_retained_labels q hA0 y hy]
    exact secondFiniteResidueLabels_independent q
  have hfz:z 2=8*z 0*z 6:=hf0
  have hgz:z 3=8*z 1*z 6:=hg0
  have H1:=biActualHighSelected z 1
  have H2:=biActualHighSelected z 2
  rw [hlabels,hfields] at H1 H2
  have heq:z 20=6*evalR 41 z biProjectedRow1:=by
    change 3*ρ (u 9)=6*evalR 41 z biProjectedRow1
    change evalR 41 z biProjectedRow1=_ at H1
    rw [H1];exact hη0
  have hH':evalR 41 z biProjectedRow2=0:=by
    change evalR 41 z biProjectedRow2=_ at H2
    exact H2.trans hH0
  have h10:algebraMap ℚ E (-2)*evalR 41 z biProjectedRow1+
      (algebraMap ℚ E 3*(z 0*z 3+z 1*z 2)+algebraMap ℚ E 80*(z 0*z 1*z 6))=0:=by
    change evalR 41 z biProjectedRow1=_ at H1
    rw [H1,map_neg,map_ofNat,map_ofNat,map_ofNat]
    let p:=finiteScalePick 3 (finiteHighTriple (NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))) (finiteLowRowJet (ρ∘u)) 1)
    let α:=ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30)
    let β:=ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29)
    change -2*p+(3*(α*ρ (u 4)+β*ρ (u 3))+80*(α*β*ρ R))=0
    simpa only [add_assoc,mul_assoc] using hm0
  have hlow:=biActualLowSelected_zero z (by rw [hlabels,hfields];exact hlo)
  exact chartRetained1_original_rows_excluded z hfz hgz heq hH' h10
    hlow.1 hlow.2.1 hlow.2.2.1 hlow.2.2.2.1 hlow.2.2.2.2.1 hlow.2.2.2.2.2.1 hlow.2.2.2.2.2.2 hAI

#print axioms secondFinite_actual_chart1_excluded
end
end MultiplicationBudget.BReflection.Semilinear
