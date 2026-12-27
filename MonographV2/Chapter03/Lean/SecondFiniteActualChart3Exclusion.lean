import SecondFiniteActualChart0Exclusion
import SecondFiniteActualUPoleResidue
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

/-- Actual original retained two-column chart with finite x and polar u.
No independent row or rank premise enters the original prime exclusion. -/
theorem secondFinite_actual_chart3_excluded (q:SecondActualPrime)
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
    (hx:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x≤1)
    (hup:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.u):False:=by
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
  obtain ⟨hF,hG⟩:=secondFinite_actual_u_pole_two_cubics_any_c q A B hA0 hB0 hA.le hLam hB ha hb' hd hf hg' hs hr' ht hx hup
  have hM:=secondFinite_actual_u_pole_mixed q A B hA0 hB0 hA.le hLam hB ha hb' hd hf hg' hs hr' ht hx hup
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ:=IsLocalRing.residue I
  let X0:I:=⟨secondOriginalEvenRow.x,hx⟩
  obtain ⟨hf0,hg0,hη0,hh1,hh0⟩:=secondFinite_actual_u_pole_residue q A B hA0 hB0 hA hF hG hM y u hy hu X0 rfl
  let z:ℕ→E:=biChartAssignment (ρ∘y) (ρ∘u) (ρ X0) 0
  have hlabels:biScalarLabels z=ρ∘y:=biChartAssignment_labels _ _ _ _
  have hfields:biScalarFields z=ρ∘u:=biChartAssignment_fields _ _ _ _
  have hAI:AlgebraicIndependent ℚ (biScalarLabels z):=by
    rw [hlabels,secondFinite_retained_labels q hA0 y hy]
    exact secondFiniteResidueLabels_independent q
  have hfz:z 2=0:=hf0
  have hgz:z 3=0:=hg0
  have H0:=biActualHighSelected z 0
  have H1:=biActualHighSelected z 1
  have H2:=biActualHighSelected z 2
  rw [hlabels,hfields] at H0 H1 H2
  change evalR 41 z biProjectedRow0=_ at H0
  change evalR 41 z biProjectedRow1=_ at H1
  change evalR 41 z biProjectedRow2=_ at H2
  have heta:z 20=z 4*evalR 41 z biProjectedRow2:=by
    change 3*ρ (u 9)=ρ X0*evalR 41 z biProjectedRow2
    rw [H2];exact hη0
  let Y:=NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))
  let w:=finiteLowRowJet (ρ∘u)
  let p:=finiteScalePick 3 (finiteHighTriple Y w 0)
  let q1:=finiteScalePick 3 (finiteHighTriple Y w 1)
  let H:=finiteScalePick 3 (finiteHighTriple Y w 2)
  change 2*q1=ρ X0*H at hh1
  change 3*p+(ρ X0)^2*H=0 at hh0
  have htwo:(2:E)≠0:=by rw [←map_ofNat (algebraMap ℚ E) 2];exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have hthree:(3:E)≠0:=by rw [←map_ofNat (algebraMap ℚ E) 3];exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have hq:q1=(ρ X0*H)/2:=(eq_div_iff htwo).mpr (by rw [mul_comm q1 2];exact hh1)
  have hp:p= -((ρ X0)^2*H)/3:=(eq_div_iff hthree).mpr (by rw [mul_comm p 3];linear_combination hh0)
  have h10:evalR 41 z biProjectedRow1+algebraMap ℚ E (-1/2)*(z 4*evalR 41 z biProjectedRow2)=0:=by
    rw [H1,H2,show algebraMap ℚ E (-1/2)=-(1:E)/2 by rw [map_div₀,map_neg,map_one,map_ofNat]]
    change q1+(-(1:E)/2)*(ρ X0*H)=0
    rw [hq]
    ring
  have h11:evalR 41 z biProjectedRow0+algebraMap ℚ E (1/3)*(z 4*z 4*evalR 41 z biProjectedRow2)=0:=by
    rw [H0,H2,show algebraMap ℚ E (1/3)=(1:E)/3 by rw [map_div₀,map_one,map_ofNat]]
    change p+(1:E)/3*(ρ X0*ρ X0*H)=0
    rw [hp]
    ring
  have hlow:=biActualLowSelected_zero z (by rw [hlabels,hfields];exact hlo)
  exact chartRetained3_original_rows_excluded z hfz hgz heta h10 h11
    hlow.1 hlow.2.1 hlow.2.2.1 hlow.2.2.2.1 hlow.2.2.2.2.1 hlow.2.2.2.2.2.1 hlow.2.2.2.2.2.2 hAI

#print axioms secondFinite_actual_chart3_excluded
end
end MultiplicationBudget.BReflection.Semilinear
