import SecondFiniteActualChartCoordinates
import SecondFiniteActualPoleReciprocal
import SecondFiniteActualMixedScalar
import SecondFiniteActualFGCoordinates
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

private def inverseResidueK3:PencilSource:=
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let Q:=finiteHighQ Y w e
  let W:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  (finiteMixedCoeff Y (shiftR3 Q W U)).snd

/-- Actual reciprocal chart residue conditions. The inverse is integral,
including an inverse whose residue is zero (the original v=∞ case). -/
theorem secondFinite_actual_inverse_residue (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0) (hA:(actualSecondHeightOne q).valuation PencilSource A<1)
    (hH:(actualSecondHeightOne q).valuation PencilSource (secondFiniteActualH.snd/(A*B))<1)
    (heta:(actualSecondHeightOne q).valuation PencilSource
      (secondOriginalEvenRow.x*secondFiniteActualH.snd/(A*B)-6*(secondFiniteActualH1.snd/(A*B)))<1)
    (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
      (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j)
    (R:SecondFiniteInteger q)
    (hf:(actualSecondHeightOne q).valuation PencilSource (secondOriginalEvenRow.f/A-8*(actualSecondShiftedA/A)*(R:PencilSource))<1)
    (hg:(actualSecondHeightOne q).valuation PencilSource (secondOriginalOddRow.g/B-8*(secondFiniteShiftedB/B)*(R:PencilSource))<1)
    (hm:(actualSecondHeightOne q).valuation PencilSource
        (secondFiniteActualJ8.snd/(A*B)+inverseResidueK3/(A*B)*(R:PencilSource))<1):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ:=IsLocalRing.residue I
    let Y:=NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))
    let w:=finiteLowRowJet (ρ∘u)
    let α:=ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30)
    let β:=ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29)
    let h1:=finiteScalePick 3 (finiteHighTriple Y w 1)
    ρ (u 3)=8*α*ρ R ∧ ρ (u 4)=8*β*ρ R ∧
    finiteScalePick 3 (finiteHighTriple Y w 2)=0 ∧
    3*ρ (u 9)=6*h1 ∧
    -2*h1+3*(α*ρ (u 4)+β*ρ (u 3))+80*α*β*ρ R=0:=by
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
  obtain ⟨hF,hG⟩:=secondFinite_actual_fg_coordinates q A B hA0 hB0 u hu
  have hsmall (v:I) (hv:V (v:PencilSource)<1):ρ v=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((V.mem_maximalIdeal_iff).2 hv)
  have hf0:ρ (u 3-8*α*R)=0:=hsmall _ (by
    change V ((u 3:PencilSource)-8*(α:PencilSource)*(R:PencilSource))<1
    rw [hF,hcoords.1];exact hf)
  have hg0:ρ (u 4-8*β*R)=0:=hsmall _ (by
    change V ((u 4:PencilSource)-8*(β:PencilSource)*(R:PencilSource))<1
    rw [hG,hcoords.2.1];exact hg)
  obtain ⟨v1,hv1,hres1⟩:=secondFinite_actual_high_projection q A B hA0 hB0 hA y u hy hu 1
  obtain ⟨vH,hvH,hresH⟩:=secondFinite_actual_high_projection q A B hA0 hB0 hA y u hy hu 2
  change (v1:PencilSource)=secondFiniteActualH1.snd/(A*B) at hv1
  change (vH:PencilSource)=secondFiniteActualH.snd/(A*B) at hvH
  change ρ v1=finiteScalePick 3 (finiteHighTriple Y w 1) at hres1
  change ρ vH=finiteScalePick 3 (finiteHighTriple Y w 2) at hresH
  have hH0:ρ vH=0:=hsmall vH (by rw [hvH];exact hH)
  have heta0:ρ (η-6*v1)=0:=hsmall _ (by
    change V ((η:PencilSource)-6*(v1:PencilSource))<1
    rw [hcoords.2.2,hv1];exact heta)
  let YY:=secondOriginalDualTarget
  let ww:=secondOriginalDualRow
  let e:=ww.x*hOf YY (sectionT YY {ww with x:=0})
  let Q:=finiteHighQ YY ww e
  let W:=finiteHighV YY ww e
  let U:=finiteHighU YY ww e
  let K:=(finiteMixedCoeff YY (shiftR3 Q W U)).snd
  change V (secondFiniteActualJ8.snd/(A*B)+K/(A*B)*(R:PencilSource))<1 at hm
  have hK:3*K=1920*actualSecondShiftedA*secondFiniteShiftedB-8*secondFiniteActualH.snd:=secondFinite_actual_leading.2.2
  have hJ:=secondFinite_actual_J8_scalar
  let M:I:= -2*v1+3*(α*u 4+β*u 3)+80*α*β*R
  have hMeq:(M:PencilSource)=
      (secondFiniteActualJ8.snd/(A*B)+K/(A*B)*(R:PencilSource))/8+
      ((η:PencilSource)-6*(v1:PencilSource))/2+(vH:PencilSource)/3*(R:PencilSource):=by
    change -2*(v1:PencilSource)+3*((α:PencilSource)*(u 4:PencilSource)+(β:PencilSource)*(u 3:PencilSource))+
      80*(α:PencilSource)*(β:PencilSource)*(R:PencilSource)=_
    rw [hcoords.1,hcoords.2.1,hcoords.2.2,hF,hG,hv1,hvH,hJ]
    have hK':K=(1920*actualSecondShiftedA*secondFiniteShiftedB-8*secondFiniteActualH.snd)/3:=by
      apply (eq_div_iff (by norm_num: (3:PencilSource)≠0)).mpr
      rwa [mul_comm K 3]
    rw [hK']
    field_simp [hA0,hB0]
    ring
  have h8:V (8:PencilSource)=1:=secondAdic_nat_unit q 8 (by decide)
  have h2:V (2:PencilSource)=1:=secondAdic_nat_unit q 2 (by decide)
  have h3:V (3:PencilSource)=1:=secondAdic_nat_unit q 3 (by decide)
  have hm8:V ((secondFiniteActualJ8.snd/(A*B)+K/(A*B)*(R:PencilSource))/8)<1:=by rw [map_div₀,h8,div_one];exact hm
  have he2:V (((η:PencilSource)-6*(v1:PencilSource))/2)<1:=by rw [map_div₀,h2,div_one,hcoords.2.2,hv1];exact heta
  have hH3:V ((vH:PencilSource)/3)<1:=by rw [map_div₀,h3,div_one,hvH];exact hH
  have hHR:V ((vH:PencilSource)/3*(R:PencilSource))<1:=by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left R.property zero_le).trans_lt (by simpa only [mul_one] using hH3)
  have hM0:ρ M=0:=hsmall _ (by rw [hMeq];exact V.map_add_lt (V.map_add_lt hm8 he2) hHR)
  have hα:ρ α=ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30):=by unfold α;rw [map_sub,map_mul,map_algebra_rat]
  have hβ:ρ β=ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29):=by unfold β;rw [map_sub,map_mul,map_algebra_rat]
  rw [map_sub,map_mul,map_mul,map_ofNat,hα] at hf0
  rw [map_sub,map_mul,map_mul,map_ofNat,hβ] at hg0
  rw [show η=3*u 9 from rfl,map_sub,map_mul,map_mul,map_ofNat,map_ofNat,hres1] at heta0
  unfold M at hM0
  simp only [map_add,map_mul,map_neg,map_ofNat,hα,hβ,hres1] at hM0
  exact ⟨sub_eq_zero.mp hf0,sub_eq_zero.mp hg0,hresH.symm.trans hH0,sub_eq_zero.mp heta0,hM0⟩

#print axioms secondFinite_actual_inverse_residue
end
end MultiplicationBudget.BReflection.Semilinear
