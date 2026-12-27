import SecondPoleLinkPrime
import SecondFiniteActualHighBounds
import SecondFiniteDirectionScales

/-! Refined high-row bounds on the actual second pencil. The estimates
have no upper bound on the two lower remainders f and g. -/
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

theorem second_trimmed_high (q : SecondActualPrime) (A B : PencilSource)
    (hA : secondV q A ≤ 1) (hParam : secondV q trueParam ≤ secondV q A)
    (hB : 1 ≤ secondV q B) (ha : secondV q secondOriginalEvenRow.a ≤ secondV q A)
    (hb : secondV q secondOriginalOddRow.b ≤ secondV q B)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1) :
    let V := secondV q
    V (3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g)
      ≤ V A*V B ∧ V secondFiniteActualH1.snd ≤ V A*V B := by
  let V := secondV q
  let g := secondFiniteValGrade V (V A) (V B) hA
  let w : RowInput (DualNumber PencilSource) := {secondOriginalDualRow with x:=0,f:=0,g:=0}
  let Y := secondOriginalDualTarget
  let T := sectionT Y w
  have hY : g.Good Y := secondFinite_target_grade q A B hA hParam hB
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hrat (r : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber PencilSource) r) := by
    change (0:DualNumber PencilSource).snd=0 ∧ V (algebraMap ℚ PencilSource r)≤1
    refine ⟨rfl,?_⟩
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) r]
    exact secondAdic_base_le_one q _
  have hD := good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have hca : g.pure 10 w.a := by
    change w.a.snd=0 ∧ V w.a.fst≤V A
    refine ⟨?_,ha⟩
    change ((AffineB.twelfth secondOriginalDualSource).coeff 10).snd=0
    exact (hD 10).1
  have hcb : g.pure 9 w.b := by
    change w.b.fst=0 ∧ V w.b.snd≤V B
    refine ⟨?_,hb⟩
    change ((AffineB.twelfth secondOriginalDualSource).coeff 9).fst=0
    exact (hD 9).1
  have hcd : g.pure 8 w.d := by
    change w.d.snd=0 ∧ V w.d.fst≤1
    refine ⟨?_,hd⟩
    change ((AffineB.twelfth secondOriginalDualSource).coeff 8).snd=0
    exact (hD 8).1
  have h := finite_high_section_mixed g hrat hy hY w hca hcb hcd (g.zero 6) (g.zero 5) rfl
  change finiteValColor V (V A) (V B) 3 ((pOf Y T).coeff 7) ∧
    finiteValColor V (V A) (V B) 3 ((lOf Y T).coeff 3-(wOf Y T).coeff 2*0-
      (wOf Y T).coeff 1*0) at h
  rw [mul_zero,mul_zero,sub_zero,sub_zero] at h
  obtain ⟨he₀,he₁⟩ := SecondPole.erase_fg hy secondOriginalDualRow
  change 3*secondFiniteActualH0=3*(pOf Y T).coeff 7+
    2*secondOriginalDualRow.f*secondOriginalDualRow.g at he₀
  change secondFiniteActualH1=(lOf Y T).coeff 3 at he₁
  have hG : secondOriginalDualRow.g.fst=0 := by
    have hl := actual_secondDivisions_graded.2.2.1
    change ((lOf (AffineB.F secondOriginalDualSource)
      (AffineB.twelfth secondOriginalDualSource)).coeff 5).fst=0
    exact (hl 5).1
  have hs : 3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g=
      3*((pOf Y T).coeff 7).snd := by
    have h' := congrArg TrivSqZeroExt.snd he₀
    change 3*secondFiniteActualH0.snd+0*secondFiniteActualH0.fst=
      3*((pOf Y T).coeff 7).snd+0*((pOf Y T).coeff 7).fst+
        (2*secondOriginalEvenRow.f*secondOriginalOddRow.g+
          (2*secondOriginalDualRow.f.snd+0*secondOriginalEvenRow.f)*secondOriginalDualRow.g.fst) at h'
    rw [hG] at h'
    linear_combination h'
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  change V (3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g)
    ≤ V A*V B ∧ V secondFiniteActualH1.snd ≤ V A*V B
  rw [hs,he₁,map_mul,h3,one_mul]
  exact ⟨h.1.2,h.2.2⟩

theorem second_no_fg_bound (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a ≤ 1)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1) :
    let V := secondV q
    let d := max (V secondOriginalEvenRow.a) (V trueParam)
    let e := max (V secondOriginalOddRow.b) 1
    V (3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g)
      ≤ d*e ∧ V secondFiniteActualH1.snd ≤ d*e := by
  let V := secondV q
  obtain ⟨D,hD⟩ : ∃ D, V D=max (V secondOriginalEvenRow.a) (V trueParam) := by
    rcases le_total (V secondOriginalEvenRow.a) (V trueParam) with h|h
    · exact ⟨trueParam,(max_eq_right h).symm⟩
    exact ⟨secondOriginalEvenRow.a,(max_eq_left h).symm⟩
  obtain ⟨E,hE⟩ : ∃ E, V E=max (V secondOriginalOddRow.b) 1 := by
    rcases le_total (V secondOriginalOddRow.b) 1 with h|h
    · exact ⟨1,by rw [map_one,max_eq_right h]⟩
    exact ⟨secondOriginalOddRow.b,(max_eq_left h).symm⟩
  have h := second_trimmed_high q D E
    (hD.trans_le (max_le ha (secondAdic_trueParam_small q).le))
    ((le_max_right _ _).trans hD.ge) ((le_max_right _ _).trans hE.ge)
    ((le_max_left _ _).trans hD.ge) ((le_max_left _ _).trans hE.ge) hd
  dsimp only at h
  change secondV q D=_ at hD
  change secondV q E=_ at hE
  rw [hD,hE] at h
  exact h

#print axioms second_trimmed_high
#print axioms second_no_fg_bound

end
end MultiplicationBudget.BReflection.Semilinear


/-! The two distinct degrees of μ apply to the original h₁ and to the
error after the h₀ product is removed. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem maximum_product (a b z μ A B : Γ) (hm : μ ≤ 1)
    (hz : z ≤ A*B) (hA : μ*z ≤ A) (hB : μ ≤ B)
    (ha : a ≤ max A z) (hb : b ≤ max B 1) :
    μ*(max a z * max b 1) ≤ A*B := by
  have hle : max a z * max b 1 ≤ max A z * max B 1 :=
    mul_le_mul (max_le ha (le_max_right _ _)) (max_le hb (le_max_right _ _)) zero_le zero_le
  apply (mul_le_mul_of_nonneg_left hle (show 0 ≤ μ from zero_le)).trans
  rcases le_total z A with h|h
  · rw [max_eq_left h]
    rcases le_total 1 B with h'|h'
    · rw [max_eq_left h']
      exact mul_le_of_le_one_left zero_le hm
    rw [max_eq_right h',mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_left hB zero_le
  rw [max_eq_right h]
  rcases le_total 1 B with h'|h'
  · rw [max_eq_left h',←mul_assoc]
    exact mul_le_mul_of_nonneg_right hA zero_le
  rw [max_eq_right h',mul_one]
  exact (mul_le_of_le_one_left zero_le hm).trans hz

#print axioms maximum_product
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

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


theorem second_intermediate_high (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a ≤ 1)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1)
    (μ A B : PencilSource) (hμ : secondV q μ<1) (hA : A≠0) (hB : B≠0)
    (hz : secondV q trueParam ≤ secondV q A*secondV q B)
    (hμz : secondV q μ*secondV q trueParam ≤ secondV q A)
    (hμB : secondV q μ ≤ secondV q B)
    (hα : secondV q actualSecondShiftedA ≤ secondV q A)
    (hβ : secondV q secondFiniteShiftedB ≤ secondV q B) :
    let V := secondV q
    V (μ*secondFiniteActualH1.snd) ≤ V A*V B ∧
    V (μ^2*(3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g))
      < V A*V B := by
  let V := secondV q
  have hrat : V (algebraMap ℚ PencilSource (3/8)) ≤ 1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have h30 : V (secondOriginalTargetLabels 30)=V trueParam := by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h29 : V (secondOriginalTargetLabels 29)=1 := by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
  have h₁ : V secondOriginalEvenRow.a ≤ max (V A) (V trueParam) := by
    have h : V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 30) ≤ V trueParam := by
      rw [map_mul,h30]
      exact mul_le_of_le_one_left zero_le hrat
    have hl := V.map_add_le (hα.trans (le_max_left _ (V trueParam))) (h.trans (le_max_right _ _))
    unfold actualSecondShiftedA at hl
    rwa [sub_add_cancel] at hl
  have h₂ : V secondOriginalOddRow.b ≤ max (V B) 1 := by
    have h : V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 29) ≤ 1 := by
      rw [map_mul,h29,mul_one]
      exact hrat
    have hl := V.map_add_le (hβ.trans (le_max_left _ 1)) (h.trans (le_max_right _ _))
    unfold secondFiniteShiftedB at hl
    rwa [sub_add_cancel] at hl
  have hb := SecondPole.maximum_product _ _ _ _ _ _ hμ.le hz hμz hμB h₁ h₂
  obtain ⟨hu,hv⟩ := second_no_fg_bound q ha hd
  dsimp only
  constructor
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hv zero_le).trans hb
  rw [map_mul,map_pow,pow_two,mul_assoc]
  have hpos := mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA))
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB))
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hu zero_le).trans hb) zero_le).trans_lt
      (mul_lt_of_lt_one_left hpos hμ)

#print axioms second_intermediate_high

end
end MultiplicationBudget.BReflection.Semilinear

