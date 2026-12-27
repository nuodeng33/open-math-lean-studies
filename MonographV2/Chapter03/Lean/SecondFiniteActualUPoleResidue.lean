import SecondFiniteActualChartCoordinates
import SecondFiniteActualUPoleTwoCubicsAnyC
import SecondFiniteActualMixedBounds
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

/-- True finite-x, polar-u mixed leading coefficient is small. -/
theorem secondFinite_actual_u_pole_mixed (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hA:(actualSecondHeightOne q).valuation PencilSource A≤1)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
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
    (hx:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x≤1)
    (hu:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.u):
    (actualSecondHeightOne q).valuation PencilSource (secondFiniteActualJ8.snd/(A*B))<1:=by
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let Q:=finiteHighQ Y w e
  let W:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  let K0:=(finiteMixedCoeff Y (shiftR0 Q W)).snd
  let K1:=(finiteMixedCoeff Y (shiftR1 Q W U)).snd
  let K2:=(finiteMixedCoeff Y (shiftR2 Q W U)).snd
  let K3:=(finiteMixedCoeff Y (shiftR3 Q W U)).snd
  let x:=secondOriginalEvenRow.x
  let u:=secondOriginalEvenRow.u
  have Bnd:=secondFinite_actual_mixed_bounds q A B hA0 hB0 hA hLam hB ha hb hd hf hg hs hr ht
  change V K0≤V A*V B ∧ V K1≤V A*V B ∧ V K2≤V A*V B ∧ V K3≤V A*V B ∧
    V secondFiniteActualJ8.snd≤V A*V B ∧ V secondFiniteActualS8.snd≤V A*V B at Bnd
  have hdiv {p:PencilSource} (hp:V p≤V A*V B):V (p/(A*B))≤1:=by
    rw [map_div₀,map_mul];exact div_le_one_of_le₀ hp zero_le
  have hEq:K0+K1*x+K2*x^2+K3*x^3+secondFiniteActualJ8.snd*u-x*secondFiniteActualS8.snd=0:=secondFinite_actual_mixed_cubic
  exact second_finite_u_pole_cubic V x u secondFiniteActualJ8.snd K0 K1 K2 K3 secondFiniteActualS8.snd (A*B)
    (mul_ne_zero hA0 hB0) hx hu (hdiv Bnd.1) (hdiv Bnd.2.1) (hdiv Bnd.2.2.1) (hdiv Bnd.2.2.2.1) (hdiv Bnd.2.2.2.2.2) hEq

/-- Actual finite-x, polar-u normalized residues, from the same physical
lift and the true mixed cubic and E0. These are precisely original (2). -/
theorem secondFinite_actual_u_pole_residue (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0) (hA:(actualSecondHeightOne q).valuation PencilSource A<1)
    (hf:(actualSecondHeightOne q).valuation PencilSource (secondOriginalEvenRow.f/A)<1)
    (hg:(actualSecondHeightOne q).valuation PencilSource (secondOriginalOddRow.g/B)<1)
    (hm:(actualSecondHeightOne q).valuation PencilSource (secondFiniteActualJ8.snd/(A*B))<1)
    (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
      (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j)
    (X0:SecondFiniteInteger q) (hX0:(X0:PencilSource)=secondOriginalEvenRow.x):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ:=IsLocalRing.residue I
    let Y:=NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))
    let w:=finiteLowRowJet (ρ∘u)
    let H:=finiteScalePick 3 (finiteHighTriple Y w 2)
    let h1:=finiteScalePick 3 (finiteHighTriple Y w 1)
    let h0:=finiteScalePick 3 (finiteHighTriple Y w 0)
    ρ (u 3)=0 ∧ ρ (u 4)=0 ∧ 3*ρ (u 9)=ρ X0*H ∧
      2*h1=ρ X0*H ∧ 3*h0+(ρ X0)^2*H=0:=by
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
  have hf0:ρ (u 3)=0:=hsmall _ (by rw [hF];exact hf)
  have hg0:ρ (u 4)=0:=hsmall _ (by rw [hG];exact hg)
  obtain ⟨v0,hv0,hres0⟩:=secondFinite_actual_high_projection q A B hA0 hB0 hA y u hy hu 0
  obtain ⟨v1,hv1,hres1⟩:=secondFinite_actual_high_projection q A B hA0 hB0 hA y u hy hu 1
  obtain ⟨vH,hvH,hresH⟩:=secondFinite_actual_high_projection q A B hA0 hB0 hA y u hy hu 2
  change (v0:PencilSource)=secondFiniteActualH0.snd/(A*B) at hv0
  change (v1:PencilSource)=secondFiniteActualH1.snd/(A*B) at hv1
  change (vH:PencilSource)=secondFiniteActualH.snd/(A*B) at hvH
  change ρ v0=finiteScalePick 3 (finiteHighTriple Y w 0) at hres0
  change ρ v1=finiteScalePick 3 (finiteHighTriple Y w 1) at hres1
  change ρ vH=finiteScalePick 3 (finiteHighTriple Y w 2) at hresH
  have hηeq:η=X0*vH:=by
    apply Subtype.ext
    change (η:PencilSource)=(X0:PencilSource)*(vH:PencilSource)
    rw [hcoords.2.2,hX0,hvH];ring
  have hηρ:=congrArg ρ hηeq
  change ρ (3*u 9)=ρ (X0*vH) at hηρ
  rw [map_mul,map_mul,map_ofNat,hresH] at hηρ
  let M:I:=2*v1-η+6*(α*u 4+β*u 3)
  have hJ:=secondFinite_actual_J8_scalar
  have hMeq:(M:PencilSource)=secondFiniteActualJ8.snd/(A*B)/4:=by
    change 2*(v1:PencilSource)-(η:PencilSource)+6*((α:PencilSource)*(u 4:PencilSource)+(β:PencilSource)*(u 3:PencilSource))=_
    rw [hv1,hcoords.2.2,hcoords.1,hcoords.2.1,hF,hG,hJ]
    field_simp [hA0,hB0]
    ring
  have h4:V (4:PencilSource)=1:=secondAdic_nat_unit q 4 (by decide)
  have hm0:ρ M=0:=hsmall _ (by rw [hMeq,map_div₀,h4,div_one];exact hm)
  unfold M at hm0
  simp only [map_add,map_sub,map_mul,map_ofNat,hf0,hg0,mul_zero,add_zero,hres1] at hm0
  have hη':ρ η=3*ρ (u 9):=by unfold η;rw [map_mul,map_ofNat]
  rw [hη',hηρ] at hm0
  have hh1:=sub_eq_zero.mp hm0
  have hE0:vH*X0^2=6*v0+6*X0*v1:=by
    apply Subtype.ext
    change (vH:PencilSource)*(X0:PencilSource)^2=6*(v0:PencilSource)+6*(X0:PencilSource)*(v1:PencilSource)
    rw [hvH,hX0,hv0,hv1]
    calc
      _=(secondFiniteActualH.snd*secondOriginalEvenRow.x^2)/(A*B):=by ring
      _=(6*secondFiniteActualH0.snd+6*secondOriginalEvenRow.x*secondFiniteActualH1.snd)/(A*B):=by rw [secondFiniteActual_high_zero]
      _=_:=by ring
  have hEρ:=congrArg ρ hE0
  simp only [map_mul,map_pow,map_add,map_ofNat,hres0,hres1,hresH] at hEρ
  refine ⟨hf0,hg0,hηρ,hh1,?_⟩
  change 3*finiteScalePick 3 (finiteHighTriple Y w 0)+ (ρ X0)^2*finiteScalePick 3 (finiteHighTriple Y w 2)=0
  have htwo:(2:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 2]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have hd:(2:E)*(3*finiteScalePick 3 (finiteHighTriple Y w 0)+(ρ X0)^2*finiteScalePick 3 (finiteHighTriple Y w 2))=0:=by
    linear_combination -hEρ-3*(ρ X0)*hh1
  exact (mul_eq_zero.mp hd).resolve_left htwo

#print axioms secondFinite_actual_u_pole_mixed
#print axioms secondFinite_actual_u_pole_residue
end
end MultiplicationBudget.BReflection.Semilinear
