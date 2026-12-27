import SecondFiniteActualChartCoordinates
import SecondFiniteActualPoleVZero
import SecondFiniteActualPoleEta

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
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

/-- The genuine original x-pole with projective v=0 gives exactly the first
chart's four normalized conditions on the same physical y/u witnesses.
The valuation inequalities are the actual previously derived consequences;
no separate algebraic independence premise is introduced here. -/
theorem secondFinite_actual_vzero_residue (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hA:(actualSecondHeightOne q).valuation PencilSource A<1)
    (hshiftA:(actualSecondHeightOne q).valuation PencilSource (actualSecondShiftedA/A)<1)
    (hshiftB:(actualSecondHeightOne q).valuation PencilSource (secondFiniteShiftedB/B)<1)
    (hH:(actualSecondHeightOne q).valuation PencilSource (secondFiniteActualH.snd/(A*B))<1)
    (heta:(actualSecondHeightOne q).valuation PencilSource
      (secondOriginalEvenRow.x*secondFiniteActualH.snd/(A*B)-6*(secondFiniteActualH1.snd/(A*B)))<1)
    (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
        (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
          (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ:=IsLocalRing.residue I
    let Y:=NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))
    let w:=finiteLowRowJet (ρ∘u)
    ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30)=0 ∧
    ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29)=0 ∧
    finiteScalePick 3 (finiteHighTriple Y w 2)=0 ∧
    3*ρ (u 9)=6*finiteScalePick 3 (finiteHighTriple Y w 1):=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ:=IsLocalRing.residue I
  let Y:=NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))
  let w:=finiteLowRowJet (ρ∘u)
  let α:I:=u 0-algebraMap ℚ I (3/8)*y 30
  let β:I:=u 1-algebraMap ℚ I (3/8)*y 29
  let η:I:=3*u 9
  have hcoords:=secondFinite_actual_chart_coordinates q A B hA0 hB0 y u hy hu
  change (α:PencilSource)=actualSecondShiftedA/A ∧ (β:PencilSource)=secondFiniteShiftedB/B ∧
    (η:PencilSource)=secondOriginalEvenRow.x*secondFiniteActualH.snd/(A*B) at hcoords
  have hsmall (v:I) (hv:V (v:PencilSource)<1):ρ v=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((V.mem_maximalIdeal_iff).2 hv)
  have ha0:ρ α=0:=hsmall α (by rw [hcoords.1];exact hshiftA)
  have hb0:ρ β=0:=hsmall β (by rw [hcoords.2.1];exact hshiftB)
  obtain ⟨v1,hv1,hres1⟩:=secondFinite_actual_high_projection q A B hA0 hB0 hA y u hy hu 1
  obtain ⟨vH,hvH,hresH⟩:=secondFinite_actual_high_projection q A B hA0 hB0 hA y u hy hu 2
  change (v1:PencilSource)=secondFiniteActualH1.snd/(A*B) at hv1
  change (vH:PencilSource)=secondFiniteActualH.snd/(A*B) at hvH
  have hH0:ρ vH=0:=hsmall vH (by rw [hvH];exact hH)
  have heta0:ρ (η-6*v1)=0:=hsmall _ (by
    change V ((η:PencilSource)-6*(v1:PencilSource))<1
    rw [hcoords.2.2,hv1]
    exact heta)
  change ρ v1=finiteScalePick 3 (finiteHighTriple Y w 1) at hres1
  change ρ vH=finiteScalePick 3 (finiteHighTriple Y w 2) at hresH
  refine ⟨?_,?_,hresH.symm.trans hH0,?_⟩
  · unfold α at ha0
    simpa only [map_sub,map_mul,map_algebra_rat] using ha0
  · unfold β at hb0
    simpa only [map_sub,map_mul,map_algebra_rat] using hb0
  · unfold η at heta0
    rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat,hres1] at heta0
    exact sub_eq_zero.mp heta0

#print axioms secondFinite_actual_vzero_residue
end
end MultiplicationBudget.BReflection.Semilinear
