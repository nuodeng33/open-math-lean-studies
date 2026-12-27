import SecondFiniteActualLiftPriorities
import SecondFiniteActualInverseResidue
import SecondFiniteActualUPoleResidue
import SecondFiniteActualPoleVZero
import SecondFiniteActualVZeroResidue
import SecondFiniteBiJetRowConsumer
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1500000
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
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

/-- Original normalized polar chart bundle: full independent labels,
genuine projected seven low rows, exact three physical alternatives and
priority pivots only when the corresponding direction is lost. -/
structure SecondFinitePolarBundle {E:Type} [Field E] [Algebra ℚ E]
    (A B:Bool) (z:ℕ→E):Prop where
  ai : AlgebraicIndependent ℚ (biScalarLabels z)
  priorityA : A=false→secondFiniteLostPriority z
  priorityB : B=false→secondFiniteLostPriority (secondFiniteSwap z)
  polar : secondFinitePolarRows A B z
  lo3 : evalR 41 (secondChartMask A B z) biProjectedRow3=0
  lo4 : evalR 41 (secondChartMask A B z) biProjectedRow4=0
  lo5 : evalR 41 (secondChartMask A B z) biProjectedRow5=0
  lo6 : evalR 41 (secondChartMask A B z) biProjectedRow6=0
  lo7 : evalR 41 (secondChartMask A B z) biProjectedRow7=0
  lo8 : evalR 41 (secondChartMask A B z) biProjectedRow8=0
  lo9 : evalR 41 (secondChartMask A B z) biProjectedRow9=0

theorem secondFinite_actual_polar_bundle (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hA:(actualSecondHeightOne q).valuation PencilSource A<1)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤(actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (keepA keepB:Bool)
    (hAc:if keepA then A=trueParam else (actualSecondHeightOne q).valuation PencilSource trueParam<(actualSecondHeightOne q).valuation PencilSource A)
    (hBc:if keepB then B=1 else 1<(actualSecondHeightOne q).valuation PencilSource B)
    (hAp:keepA=false→A=actualSecondShiftedA∨
      (A=secondOriginalEvenRow.f ∧ (actualSecondHeightOne q).valuation PencilSource actualSecondShiftedA<(actualSecondHeightOne q).valuation PencilSource A)∨
      (A=secondOriginalEvenRow.s ∧ (actualSecondHeightOne q).valuation PencilSource actualSecondShiftedA<(actualSecondHeightOne q).valuation PencilSource A ∧
      (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f<(actualSecondHeightOne q).valuation PencilSource A))
    (hBp:keepB=false→B=secondFiniteShiftedB∨
      (B=secondOriginalOddRow.g ∧ (actualSecondHeightOne q).valuation PencilSource secondFiniteShiftedB<(actualSecondHeightOne q).valuation PencilSource B)∨
      (B=secondOriginalOddRow.r ∧ (actualSecondHeightOne q).valuation PencilSource secondFiniteShiftedB<(actualSecondHeightOne q).valuation PencilSource B ∧
      (actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g<(actualSecondHeightOne q).valuation PencilSource B))
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hb:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.b≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hg:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hr:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.r≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (ht:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.t≤1)
    (hc:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.c≤1)
    (hp:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x∨
      1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.u):
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    ∃ z:ℕ→E, SecondFinitePolarBundle keepA keepB z:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ:=IsLocalRing.residue I
  obtain ⟨y,u,hy,hu,hlo⟩:=secondFinite_actual_finite_low_projection q A B hA0 hB0 hA hLam hB ha hb hd hf hg hs hr ht hc
  let full:=secondFiniteResidueConstants q∘vars 31
  let Z: E→E→ℕ→E:=secondChartLift keepA keepB full (ρ∘u)
  let Y:=NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))
  let w:=finiteLowRowJet (ρ∘u)
  let Hs (i:Fin 3):E:=finiteScalePick 3 (finiteHighTriple Y w i)
  have hm:=secondFinite_actual_masked_labels q A B hA0 hB0 hLam hB keepA keepB hAc hBc y hy
  change ρ∘y=secondLabelMask keepA keepB full at hm
  have H30:=congrFun hm 30
  have H29:=congrFun hm 29
  change ρ (y 30)=secondLabelMask keepA keepB full 30 at H30
  change ρ (y 29)=secondLabelMask keepA keepB full 29 at H29
  have hlabels (xp up:E):biScalarLabels (secondChartMask keepA keepB (Z xp up))=ρ∘y:=
    (secondChartLift_mask_labels keepA keepB full (ρ∘u) xp up).trans hm.symm
  have hfields (xp up:E):biScalarFields (secondChartMask keepA keepB (Z xp up))=ρ∘u:=
    secondChartLift_mask_fields keepA keepB full (ρ∘u) xp up
  have high (xp up:E) (i:Fin 3):
      evalR 41 (secondChartMask keepA keepB (Z xp up)) ((![biProjectedRow0,biProjectedRow1,biProjectedRow2]:Fin 3→RP) i)=Hs i:=by
    have H:=biActualHighSelected (secondChartMask keepA keepB (Z xp up)) i
    rw [hlabels xp up,hfields xp up] at H
    exact H
  have coords (xp up:E):
      Z xp up 0=ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30) ∧
      Z xp up 1=ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29) ∧
      Z xp up 2=ρ (u 3) ∧ Z xp up 3=ρ (u 4) ∧ Z xp up 4=xp ∧ Z xp up 6=up ∧
      Z xp up 8=ρ (u 7) ∧ Z xp up 9=ρ (u 8) ∧ Z xp up 20=3*ρ (u 9):=by
    have H:=secondChartLift_coordinates keepA keepB full (ρ∘u) xp up
    rw [←H30,←H29] at H
    exact H
  have hPrior:=secondFinite_actual_lift_priorities q A B hA0 hB0 hLam hB keepA keepB hAc hBc hAp hBp y u hy hu
  have finish (xp up:E) (hpolar:secondFinitePolarRows keepA keepB (Z xp up)):SecondFinitePolarBundle keepA keepB (Z xp up):=by
    have hAI:AlgebraicIndependent ℚ (biScalarLabels (Z xp up)):=by
      rw [show biScalarLabels (Z xp up)=full from secondChartLift_full_labels keepA keepB full (ρ∘u) xp up]
      exact secondFiniteResidueLabels_independent q
    have hlow:=biActualLowSelected_zero (secondChartMask keepA keepB (Z xp up)) (by
      rw [hlabels xp up,hfields xp up];exact hlo)
    exact ⟨hAI,(hPrior xp up).1,(hPrior xp up).2,hpolar,hlow.1,hlow.2.1,hlow.2.2.1,hlow.2.2.2.1,hlow.2.2.2.2.1,hlow.2.2.2.2.2.1,hlow.2.2.2.2.2.2⟩
  by_cases hx:1<V secondOriginalEvenRow.x
  · obtain ⟨h0,h1⟩:=secondFinite_actual_high_bounds q A B hA.le hLam hB ha hb hd hf hg
    have h0':V (secondFiniteActualH0.snd/(A*B))≤1:=by rw [map_div₀,map_mul];exact div_le_one_of_le₀ h0 zero_le
    have h1':V (secondFiniteActualH1.snd/(A*B))≤1:=by rw [map_div₀,map_mul];exact div_le_one_of_le₀ h1 zero_le
    obtain ⟨_,hH,hη⟩:=second_finite_pole_eta V secondOriginalEvenRow.x secondFiniteActualH.snd
      secondFiniteActualH0.snd secondFiniteActualH1.snd (A*B) (mul_ne_zero hA0 hB0) hx
      (secondAdic_nat_unit q 6 (by decide)).le h0' h1' secondFiniteActual_high_zero
    rcases lt_or_ge (V (secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)) 1 with hv|hv
    · obtain ⟨hsa,hsb⟩:=secondFinite_actual_pole_v_zero_shifts q A B hA0 hB0 hA.le hLam hB ha hb hd hf hg hs hr ht hx hv
      obtain ⟨ha0,hb0,hH0,hη0⟩:=secondFinite_actual_vzero_residue q A B hA0 hB0 hA hsa hsb hH hη y u hy hu
      obtain ⟨za,zb,zf,zg,zx,zv,zs,zr,ze⟩:=coords 0 0
      refine ⟨Z 0 0,finish 0 0 ?_⟩
      unfold secondFinitePolarRows
      left
      change Z 0 0 0=0∧Z 0 0 1=0∧evalR 41 (secondChartMask keepA keepB (Z 0 0)) biProjectedRow2=0∧_
      have H1:=high 0 0 1
      have H2:=high 0 0 2
      change evalR 41 (secondChartMask keepA keepB (Z 0 0)) biProjectedRow1=Hs 1 at H1
      change evalR 41 (secondChartMask keepA keepB (Z 0 0)) biProjectedRow2=Hs 2 at H2
      exact ⟨za.trans ha0,zb.trans hb0,H2.trans hH0,by rw [ze,H1];exact hη0⟩
    · obtain ⟨hF,hG,hM⟩:=secondFinite_actual_inverse_pole_cubics q A B hA0 hB0 hA.le hLam hB ha hb hd hf hg hs hr ht hx hv
      let R:I:=⟨(secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)⁻¹,by
        change V ((secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)⁻¹)≤1
        rw [map_inv₀];exact inv_le_one_of_one_le₀ hv⟩
      obtain ⟨hf0,hg0,hH0,hη0,hm0⟩:=secondFinite_actual_inverse_residue q A B hA0 hB0 hA hH hη y u hy hu R hF hG hM
      obtain ⟨za,zb,zf,zg,zx,zv,zs,zr,ze⟩:=coords 0 (ρ R)
      refine ⟨Z 0 (ρ R),finish 0 (ρ R) ?_⟩
      unfold secondFinitePolarRows
      right;left
      have H1:=high 0 (ρ R) 1
      have H2:=high 0 (ρ R) 2
      change evalR 41 (secondChartMask keepA keepB (Z 0 (ρ R))) biProjectedRow1=Hs 1 at H1
      change evalR 41 (secondChartMask keepA keepB (Z 0 (ρ R))) biProjectedRow2=Hs 2 at H2
      refine ⟨?_,?_,H2.trans hH0,?_,?_⟩
      · rw [zf,za,zv];exact hf0
      · rw [zg,zb,zv];exact hg0
      · rw [ze,H1];exact hη0
      · rw [H1,za,zb,zf,zg,zv]
        change -2*Hs 1+3*((ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30))*ρ (u 4)+(ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29))*ρ (u 3))+80*(ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30))*(ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29))*ρ R=0 at hm0
        exact hm0
  · have hxi:V secondOriginalEvenRow.x≤1:=le_of_not_gt hx
    have hup:1<V secondOriginalEvenRow.u:=hp.resolve_left hx
    obtain ⟨hF,hG⟩:=secondFinite_actual_u_pole_two_cubics_any_c q A B hA0 hB0 hA.le hLam hB ha hb hd hf hg hs hr ht hxi hup
    have hM:=secondFinite_actual_u_pole_mixed q A B hA0 hB0 hA.le hLam hB ha hb hd hf hg hs hr ht hxi hup
    let X0:I:=⟨secondOriginalEvenRow.x,hxi⟩
    obtain ⟨hf0,hg0,hη0,hh1,hh0⟩:=secondFinite_actual_u_pole_residue q A B hA0 hB0 hA hF hG hM y u hy hu X0 rfl
    obtain ⟨za,zb,zf,zg,zx,zv,zs,zr,ze⟩:=coords (ρ X0) 0
    refine ⟨Z (ρ X0) 0,finish (ρ X0) 0 ?_⟩
    unfold secondFinitePolarRows
    right;right
    have H0:=high (ρ X0) 0 0
    have H1:=high (ρ X0) 0 1
    have H2:=high (ρ X0) 0 2
    change evalR 41 (secondChartMask keepA keepB (Z (ρ X0) 0)) biProjectedRow0=Hs 0 at H0
    change evalR 41 (secondChartMask keepA keepB (Z (ρ X0) 0)) biProjectedRow1=Hs 1 at H1
    change evalR 41 (secondChartMask keepA keepB (Z (ρ X0) 0)) biProjectedRow2=Hs 2 at H2
    exact ⟨zf.trans hf0,zg.trans hg0,by rw [ze,zx,H2];exact hη0,
      by rw [H1,zx,H2];exact hh1,by rw [H0,zx,H2];exact hh0⟩

#print axioms secondFinite_actual_polar_bundle
end
end MultiplicationBudget.BReflection.Semilinear
