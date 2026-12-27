import SecondPoleLinkLowSlots
import SecondPoleLinkRows
import SecondFiniteActualEtaAll
import SecondOriginalXSection

/-! Valuation control for the real low slots, with x unconstrained and
both directions allowed to vary. -/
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

theorem second_undisplaced_grade (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B) :
    let V := secondV q
    let g := secondFiniteValGrade V (V A) (V B) hA
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    g.Good T ∧ g.Good (Y%ₘT) ∧ g.Good (vOf Y T) ∧ g.Good (pOf Y T) ∧
      g.Good (wOf Y T) ∧ g.Good (lOf Y T) := by
  let V := secondV q
  let g := secondFiniteValGrade V (V A) (V B) hA
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z : RowInput (DualNumber PencilSource) := {w with x:=0}
  let T := sectionT Y z
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hY : g.Good Y := secondFinite_target_grade q A B hA hParam hB
  have hrat (r : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber PencilSource) r) := by
    change (0:DualNumber PencilSource).snd=0 ∧ V (algebraMap ℚ PencilSource r)≤1
    refine ⟨rfl,?_⟩
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) r]
    exact secondAdic_base_le_one q _
  obtain ⟨ha0,hb0,hd0,hf0,hg0,_⟩ := second_original_colors
  have hca : g.pure 10 z.a := ⟨ha0,ha⟩
  have hcb : g.pure 9 z.b := ⟨hb0,hb⟩
  have hcd : g.pure 8 z.d := ⟨hd0,hd⟩
  have hcf : g.pure 6 z.f := ⟨hf0,hf⟩
  have hcg : g.pure 5 z.g := ⟨hg0,hg⟩
  have hT : g.Good T :=
    finite_high_section_zero_good g hrat hy hY z hca hcb hcd hcf hcg rfl
  have he := secondFinite_actual_eta_bound q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  have hu := finite_high_graded_div g hy (section_center Y z) hY hT
  have hh : g.pure 3 (hOf Y T) := by
    have h31 : g.pure 3 ((vOf Y T).coeff 6*(wOf Y T).coeff 1) :=
      g.period (by decide) (g.mul (hu.1 6) (hu.2.2.1 1))
    have h32 : g.pure 3 ((vOf Y T).coeff 5*(wOf Y T).coeff 2) :=
      g.period (by decide) (g.mul (hu.1 5) (hu.2.2.1 2))
    have h33 : g.pure 3 ((wOf Y T).coeff 2*(wOf Y T).coeff 1) :=
      g.mul (hu.2.2.1 2) (hu.2.2.1 1)
    unfold hOf
    simpa only [sub_eq_add_neg,two_mul,add_mul] using
      g.add (g.add (g.add (hu.1 3) (g.neg h31)) (g.neg h32)) (g.add h33 h33)
  let e := w.x*hOf Y T
  have heta : g.pure 3 e := by
    change w.x.fst*(hOf Y T).fst=0 ∧ V e.snd≤V A*V B
    refine ⟨by rw [show (hOf Y T).fst=0 from hh.1,mul_zero],?_⟩
    have hH : 3*hOf Y T=secondFiniteActualH := (actual_second_H_constant hy z).2.2.2.2
    have hsnd := congrArg TrivSqZeroExt.snd hH
    change 3*(hOf Y T).snd+0*(hOf Y T).fst=secondFiniteActualH.snd at hsnd
    have hs : 3*e.snd=secondOriginalEvenRow.x*secondFiniteActualH.snd := by
      change 3*(secondOriginalEvenRow.x*(hOf Y T).snd+w.x.snd*(hOf Y T).fst)=_
      rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,←hsnd]
      ring
    have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
    change V (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤V A*V B at he
    rwa [←hs,map_mul,h3,one_mul] at he
  have hT' : g.Good (sectionT Y w) := by
    rw [actual_original_x_section hy w]
    exact g.good_sub hT (g.mono (g.mul (hrat (1/2)) heta))
  have ht := section_center Y w
  exact ⟨hT',(g.good_div_mod Y _ hY hT' ht.monic (by rw [ht.degree])).2,
    finite_high_graded_div g hy ht hY hT'⟩

theorem second_actual_low_vanish (j : ℕ) (hj : j=9 ∨ j=10 ∨ j=11) :
    (secR secondOriginalDualTarget secondOriginalDualRow).coeff j=0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have h : (secRsub Y w).coeff j=0 := by
    rcases hj with rfl|rfl|rfl
    · exact congrFun secondOriginalDual_rows_zero (6:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (5:Fin 11)
    exact congrFun secondOriginalDual_rows_zero (4:Fin 11)
  rw [secRsub,coeff_sub,coeff_C_mul,coeff_eq_zero_above (secC_center hy w).degree.le
    (by omega : 8<j),mul_zero,sub_zero] at h
  exact h

theorem second_fifth_bound_coeff (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B) :
    let V := secondV q
    let z := secondOriginalEvenRow
    ∃ H₀ H₁ E W : PencilSource, V H₀≤V A ∧ V H₁≤V A ∧ V E≤1 ∧ V W≤V A ∧
      2*z.c*z.s-z.t^2*z.f+H₀+z.t*H₁-z.s*E-z.s^2*W=0 := by
  let V := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let S := vOf Y T
  let W := wOf Y T
  let π : DualNumber PencilSource →+* PencilSource :=
    { toFun := TrivSqZeroExt.fst, map_one' := rfl, map_zero' := rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have hP9 : P.coeff 9=S.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ht.P9,ht.P11,mul_assoc]
  obtain ⟨_,h,_⟩ := SecondPole.three_low_slots hy ht.cent ht.L7 ht.P10 hP9 w.t w.c w.s w.r
  have h10 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 10=0 :=
    second_actual_low_vanish 10 (Or.inr (Or.inl rfl))
  rw [h10,ht.L6] at h
  have h' := congrArg π h
  have hgrade := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  obtain ⟨_,hO,hS,hP,hW,_⟩ := hgrade
  have h11 : π ((pOf Y T).coeff 11)=0 := (hP 11).1
  have hr : π w.r=0 := second_original_colors.2.2.2.2.2.2.2.2.2.2
  simp only [map_zero,map_add,map_sub,map_pow,map_mul,map_ofNat,hr,h11] at h'
  have h8 : V (π (P.coeff 8)) ≤ 1 := (hP 8).2
  have h6 : V (π (S.coeff 6)) ≤ V A := (hS 6).2
  have hc : V (π (S.coeff 6)*π (P.coeff 8)-π (P.coeff 6))≤V A := by
    apply V.map_sub_le _ (hP 6).2
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h8).trans h6
  refine ⟨π ((Y%ₘT).coeff 10),π (S.coeff 6)*π (P.coeff 8)-π (P.coeff 6),
    π (P.coeff 8),π (W.coeff 2),(hO 10).2,hc,h8,(hW 2).2,?_⟩
  change 2*π w.c*π w.s-(π w.t)^2*π w.f+π ((Y%ₘT).coeff 10)+
    π w.t*(π (S.coeff 6)*π (P.coeff 8)-π (P.coeff 6))-π w.s*π (P.coeff 8)-
    (π w.s)^2*π (W.coeff 2)=0
  linear_combination -h'

#print axioms second_undisplaced_grade
#print axioms second_actual_low_vanish
#print axioms second_fifth_bound_coeff

end
end MultiplicationBudget.BReflection.Semilinear

