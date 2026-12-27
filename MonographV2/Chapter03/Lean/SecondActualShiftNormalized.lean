import SecondActualShiftPole
import SecondOriginalCubicBounds
import SecondFiniteActualLeading

/-! Normalize the original 29th target slot only by an actual field unit.
No specialization of the other labels or either source direction occurs. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

def ratio29 : PencilSource := secondOriginalTargetLabels 29 / 24

theorem ratio29_unit (q : SecondActualPrime) :
    (actualSecondHeightOne q).valuation PencilSource ratio29=1 := by
  have h := secondAdic_nat_unit q 24 (by decide)
  norm_num at h
  rw [ratio29,map_div₀,secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,h,div_one]

theorem shiftb_physical : shiftb=secondFiniteShiftedB := by
  have hy : secondOriginalDualTarget.coeff 29=secondDualTargetLabels secondOriginalTargetLabels (29:Fin 31) := by
    change secondOriginalDualTarget.coeff (29:Fin 31).val=_
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬(29:Fin 31).val=32 by decide,ite_false,zero_add]
  have h29 : (secondOriginalDualTarget.coeff 29).snd=secondOriginalTargetLabels 29 := by rw [hy];rfl
  change (8*secondOriginalDualRow.b.snd+0*secondOriginalDualRow.b.fst-
    (3*(secondOriginalDualTarget.coeff 29).snd+0*(secondOriginalDualTarget.coeff 29).fst))/8=_
  rw [h29]
  norm_num [secondFiniteShiftedB,secondOriginalOddRow]
  ring

def ratioB (n : ℕ) : PencilSource :=
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let e := w.x*hOf Y (sectionT Y {w with x:=0})
  let Q := finiteHighQ Y w e
  let V := finiteHighV Y w e
  let U := finiteHighU Y w e
  let R := match n with
    | 0 => shiftR0 Q V
    | 1 => shiftR1 Q V U
    | _ => shiftR2 Q V U
  (R.coeff 5).snd/ratio29

theorem scaled_B_value :
    let x := secondOriginalEvenRow.x
    shiftB/ratio29=ratioB 0+ratioB 1*x+ratioB 2*x^2 + (-8*(shiftb/ratio29))*x^3 := by
  let x := secondOriginalEvenRow.x
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let e := w.x*hOf Y (sectionT Y {w with x:=0})
  let Q := finiteHighQ Y w e
  let V := finiteHighV Y w e
  let U := finiteHighU Y w e
  let b₀ := ((shiftR0 Q V).coeff 5).snd
  let b₁ := ((shiftR1 Q V U).coeff 5).snd
  let b₂ := ((shiftR2 Q V U).coeff 5).snd
  let b₃ := ((shiftR3 Q V U).coeff 5).snd
  have h : b₀ + x*b₁ + x^2*b₂ + x^3*b₃ +
      secondOriginalOddRow.g*secondOriginalEvenRow.u - x*secondOriginalOddRow.r=0 :=
    secondFinite_actual_cubic_rows.2
  have h3 : b₃ = -8*secondFiniteShiftedB := secondFinite_actual_leading.2.1
  have hb : shiftB=b₀ + x*b₁ + x^2*b₂ + x^3*b₃ := by
    linear_combination actual_shift_second_row - h
  change shiftB/ratio29=b₀/ratio29+b₁/ratio29*x+b₂/ratio29*x^2 + (-8*(shiftb/ratio29))*x^3
  rw [hb,h3,shiftb_physical]
  ring

theorem actual_scaled_shift (q : SecondActualPrime) :
    let V := (actualSecondHeightOne q).valuation PencilSource
    let x := secondOriginalEvenRow.x
    let f := secondOriginalEvenRow.f
    0 < V f → V (shiftb/ratio29+1)<1 → V (shiftJ/ratio29-5*f)=V f →
    V (secondOriginalOddRow.g/ratio29)<1 → V (secondOriginalOddRow.r/ratio29)≤1 →
    V shiftA ≤ V f*(max 1 (V x))^3 → V (shiftC/ratio29) ≤ V f*(max 1 (V x))^3 →
    V (shifta*(secondOriginalOddRow.r/ratio29)) ≤ V f →
    V (ratioB 0) ≤ 1 → V (ratioB 1) ≤ 1 → V (ratioB 2) ≤ 1 →
    V x ≤ 1 ∧ V secondOriginalEvenRow.u ≤ 1 ∧ V (x*secondOriginalEvenRow.s) ≤ V f := by
  dsimp only
  let V := (actualSecondHeightOne q).valuation PencilSource
  let x := secondOriginalEvenRow.x
  let f := secondOriginalEvenRow.f
  intro hf hb hJ hg hr hA hC har h0 h1 h2
  have h8 : V 8=1 := by simpa only [Nat.cast_ofNat] using secondAdic_nat_unit q 8 (by decide)
  have h5 : V 5=1 := by simpa only [Nat.cast_ofNat] using secondAdic_nat_unit q 5 (by decide)
  have hB : 1<V x → V (shiftB/ratio29)=(V x)^3 := by
    intro hx
    rw [scaled_B_value]
    exact shift_leading_cubic V _ _ _ _ _ h0 h1 h2 hb h8 hx
  refine shift_pole_or_finite V shiftA (shiftB/ratio29) (shiftC/ratio29) f
    (secondOriginalOddRow.g/ratio29) x secondOriginalEvenRow.s (shiftJ/ratio29)
    shifta (shiftb/ratio29) (secondOriginalOddRow.r/ratio29) secondOriginalEvenRow.u
    hf hb hJ h5.le hg hr hA hC har hB actual_shift_rows.1 ?_ ?_
  · linear_combination actual_shift_second_row / ratio29
  · linear_combination actual_shift_rows.2 / ratio29

#print axioms ratio29_unit
#print axioms shiftb_physical
#print axioms scaled_B_value
#print axioms actual_scaled_shift
end
end MultiplicationBudget.BReflection.Semilinear
