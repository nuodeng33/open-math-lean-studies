import SecondFiniteActualMixedBounds
import SecondFiniteActualPoleVZero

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
local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

/-- The reciprocal chart includes the projective infinity boundary: the
inverse ratio is integral, never required to be a unit. -/
theorem secondFinite_inverse_ratio {K Γ:Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V:Valuation K Γ) {v a b:K} (hv:1≤V v) (h:V (a+b*v)<1):V (b+a*v⁻¹)<1:=by
  have hv0:v≠0:=by rintro rfl;simp at hv
  have hi:V v⁻¹≤1:=by rw [map_inv₀];exact inv_le_one_of_one_le₀ hv
  have he:b+a*v⁻¹=(a+b*v)*v⁻¹:=by rw [add_mul,mul_assoc,mul_inv_cancel₀ hv0,mul_one,add_comm]
  rw [he,map_mul]
  exact (mul_le_mul_of_nonneg_left hi zero_le).trans_lt (by simpa only [mul_one] using h)

/-- Actual three original reciprocal cubic equations, at the true x-pole,
when v=u/x³ is nonzero in the projective residue. All are strict in the
same actual original valuation (including v=∞). -/
theorem secondFinite_actual_inverse_pole_cubics (q:SecondActualPrime) (A B:PencilSource)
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
    (hx:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x)
    (hv:1≤(actualSecondHeightOne q).valuation PencilSource (secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let W:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    let invv:=(secondOriginalEvenRow.u/secondOriginalEvenRow.x^3)⁻¹
    V (secondOriginalEvenRow.f/A-8*(actualSecondShiftedA/A)*invv)<1 ∧
    V (secondOriginalOddRow.g/B-8*(secondFiniteShiftedB/B)*invv)<1 ∧
    V (secondFiniteActualJ8.snd/(A*B)+(finiteMixedCoeff Y (shiftR3 Q W U)).snd/(A*B)*invv)<1:=by
  dsimp only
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
  let v:=u/x^3
  have hV:1≤V v:=hv
  obtain ⟨ha',hb'⟩:=secondFinite_actual_pole_two_cubics_any_c q A B hA0 hB0 hA hLam hB ha hb hd hf hg hs hr ht hx
  have H:=secondFinite_actual_leading
  dsimp only at H
  rw [H.1] at ha'
  rw [H.2.1] at hb'
  have h1:=secondFinite_inverse_ratio V hV ha'
  have h2:=secondFinite_inverse_ratio V hV hb'
  change V (secondOriginalEvenRow.f/A+(-8*actualSecondShiftedA/A)*v⁻¹)<1 at h1
  change V (secondOriginalOddRow.g/B+(-8*secondFiniteShiftedB/B)*v⁻¹)<1 at h2
  change V (secondOriginalEvenRow.f/A-8*(actualSecondShiftedA/A)*v⁻¹)<1 ∧
    V (secondOriginalOddRow.g/B-8*(secondFiniteShiftedB/B)*v⁻¹)<1 ∧
    V (secondFiniteActualJ8.snd/(A*B)+K3/(A*B)*v⁻¹)<1
  have h1':V (secondOriginalEvenRow.f/A-8*(actualSecondShiftedA/A)*v⁻¹)<1:=by
    convert h1 using 1
    ring
  have h2':V (secondOriginalOddRow.g/B-8*(secondFiniteShiftedB/B)*v⁻¹)<1:=by
    convert h2 using 1
    ring
  have Bnd:=secondFinite_actual_mixed_bounds q A B hA0 hB0 hA hLam hB ha hb hd hf hg hs hr ht
  change V K0≤V A*V B ∧ V K1≤V A*V B ∧ V K2≤V A*V B ∧ V K3≤V A*V B ∧
    V secondFiniteActualJ8.snd≤V A*V B ∧ V secondFiniteActualS8.snd≤V A*V B at Bnd
  have hdiv {p:PencilSource} (hp:V p≤V A*V B):V (p/(A*B))≤1:=by
    rw [map_div₀,map_mul];exact div_le_one_of_le₀ hp zero_le
  have hEq:K0+K1*x+K2*x^2+K3*x^3+secondFiniteActualJ8.snd*u-x*secondFiniteActualS8.snd=0:=secondFinite_actual_mixed_cubic
  have h3:=second_finite_pole_cubic V x u secondFiniteActualJ8.snd K0 K1 K2 K3 secondFiniteActualS8.snd (A*B)
    (mul_ne_zero hA0 hB0) hx (hdiv Bnd.1) (hdiv Bnd.2.1) (hdiv Bnd.2.2.1) (hdiv Bnd.2.2.2.2.2) hEq
  exact ⟨h1',h2',secondFinite_inverse_ratio V hV h3⟩

#print axioms secondFinite_inverse_ratio
#print axioms secondFinite_actual_inverse_pole_cubics
end
end MultiplicationBudget.BReflection.Semilinear
