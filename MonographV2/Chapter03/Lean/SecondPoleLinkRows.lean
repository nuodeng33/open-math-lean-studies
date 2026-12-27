import SecondPoleLinkPrime
import SecondFiniteActualConstantScalar

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

/-- Recover the inactive half of every physical row before using a valuation. -/
theorem second_original_colors : SecondPole.colors secondOriginalDualRow := by
  let z := secondOriginalDualSource
  let Y := AffineB.F z
  let D := AffineB.twelfth z
  let P := pOf Y D
  let V := vOf Y D
  let g := secondDualGrade (fractionSign P31)
  have hd : g.Good D := good_twelfth g actual_secondDual_aligned
  have hl : g.Good (lOf Y D) := actual_secondDivisions_graded.2.2.1
  have hp : g.Good P := actual_secondDivisions_graded.2.2.2
  have hu : secondOriginalDualRow.u.snd=0 := by
    have h0 : ((vOf Y D).coeff 0).snd = 0 := (actual_secondDivisions_graded.1 0).1
    have hc : (AffineB.octic z).coeff 0=z 0 := by
      simp [AffineB.octic,lin4,lin2,coeff_X_pow,coeff_X,coeff_C]
    have hz : (z 0).snd=0 := (actual_secondDual_aligned (0:Fin 31)).1
    have h4 : (D.coeff 4).snd=0 := (hd 4).1
    change ((vOf Y D).coeff 0).snd+
      (2*(D.coeff 4).snd+0*(D.coeff 4).fst)-((AffineB.octic z).coeff 0).snd=0
    rw [hc,hz,h0,h4]
    ring
  refine ⟨(hd 10).1,(hd 9).1,(hd 8).1,(hl 6).1,(hl 5).1,secondFiniteActualX_snd_zero,
    (hd 4).1,hu,secondFinite_actual_c_snd_zero,?_,?_⟩
  · change (half (-(P.coeff 10))).snd = 0
    have h10 : (P.coeff 10).snd=0 := (hp 10).1
    unfold half
    change algebraMap ℚ PencilSource (1/2)*(-(P.coeff 10).snd)+0*(-(P.coeff 10).fst)=0
    rw [h10]
    ring
  change (half (V.coeff 6*P.coeff 11-P.coeff 9)).fst = 0
  have h11 : (P.coeff 11).fst = 0 := (hp 11).1
  have h9 : (P.coeff 9).fst = 0 := (hp 9).1
  unfold half
  change algebraMap ℚ PencilSource (1/2)*((V.coeff 6).fst*(P.coeff 11).fst-(P.coeff 9).fst)=0
  rw [h11,h9]
  ring

/-- An iff on each actual prime of the second normalization. The eight even
slots do not suffice on their own. All three first-order slots are present. -/
theorem second_eleven_finite_iff (q : SecondActualPrime) :
    let v := secondV q
    let w := secondOriginalEvenRow
    let u := secondOriginalOddRow
    actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔
      v w.a ≤ 1 ∧ v w.d ≤ 1 ∧ v w.f ≤ 1 ∧ v w.s ≤ 1 ∧ v w.t ≤ 1 ∧ v w.c ≤ 1 ∧
      v w.x ≤ 1 ∧ v w.u ≤ 1 ∧ v u.b ≤ 1 ∧ v u.g ≤ 1 ∧ v u.r ≤ 1 :=
  (second_unscaled_iff_rows q).trans (SecondPole.eleven (secondV q) _ second_original_colors)

#print axioms second_original_colors
#print axioms second_eleven_finite_iff

end
end MultiplicationBudget.BReflection.Semilinear

