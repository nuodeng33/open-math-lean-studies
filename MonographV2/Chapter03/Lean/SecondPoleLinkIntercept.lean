import SecondPoleLinkRows
import SecondFiniteActualLowGrade
import SecondActualMixedTop

/-! The seventh low row at a constant pole. -/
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

theorem second_constant_intercept (q : SecondActualPrime) (A B : PencilSource)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAs : secondV q A ≤ 1)
    (hParam : secondV q trueParam ≤ secondV q A) (hBl : 1 ≤ secondV q B)
    (ha : secondV q secondOriginalEvenRow.a ≤ secondV q A)
    (hb : secondV q secondOriginalOddRow.b ≤ secondV q B)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1)
    (hf : secondV q secondOriginalEvenRow.f ≤ secondV q A)
    (hg : secondV q secondOriginalOddRow.g ≤ secondV q B)
    (hs : secondV q secondOriginalEvenRow.s < secondV q A)
    (hr : secondV q secondOriginalOddRow.r < secondV q B)
    (ht : secondV q secondOriginalEvenRow.t ≤ 1)
    (hc : 1 < secondV q secondOriginalEvenRow.c)
    (he : secondV q (secondOriginalEvenRow.x*secondFiniteActualH.snd) < secondV q A*secondV q B) :
    secondV q secondFiniteActualH0.snd < secondV q A*secondV q B := by
  let V := secondV q
  let w := secondOriginalDualRow
  let Y := secondOriginalDualTarget
  let x : RowInput (DualNumber PencilSource) := {w with c:=0}
  let z : RowInput (DualNumber PencilSource) := {x with x:=0}
  let Z := sectionT Y z
  let P := pOf Y (secD Y x)
  let W := vOf Y Z
  let e := x.x*hOf Y Z
  let M := V A*V B
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA)
  have hk := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB)
  have hM := mul_pos hp hk
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hc0 : V (0:PencilSource) ≤ 1 := by rw [map_zero];exact zero_le
  have hlo := secondFinite_actual_low_grade q A B 0 hAs hParam hBl ha hb hd hf hg hs.le hr.le ht hc0 he.le 7 (by decide)
  have h7 : V ((secRsub Y x).coeff 7).snd ≤ M := hlo.2
  have hc7 : (secC Y x).coeff 7=0 := (secC_center hy x).prev (by decide)
  have hw7 : (secRsub Y w).coeff 7=0 := congrFun secondOriginalDual_rows_zero 7
  have hP : (secRsub Y x).coeff 7=w.c*P.coeff 7 := by
    have h := actual_original_low_c_affine hy w 7 (by decide)
    change (secRsub Y w).coeff 7=(secRsub Y x).coeff 7-w.c*(P.coeff 7-P.coeff 8*(secC Y x).coeff 7) at h
    rw [hw7,hc7,mul_zero,sub_zero] at h
    exact sub_eq_zero.mp h.symm
  rw [hP] at h7
  change V (w.c.fst*(P.coeff 7).snd+w.c.snd*(P.coeff 7).fst) ≤ M at h7
  rw [show w.c.snd=0 from secondFinite_actual_c_snd_zero,zero_mul,add_zero,map_mul] at h7
  have hv : V (P.coeff 7).snd < M := by
    have hlt := h7.trans_lt (lt_mul_of_one_lt_left hM hc)
    exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans hc)).mp hlt
  let g := secondFiniteValGrade V (V A) (V B) hAs
  have hY : g.Good Y := secondFinite_target_grade q A B hAs hParam hBl
  have hrat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber PencilSource) c) := by
    change (0:DualNumber PencilSource).snd=0 ∧ V (algebraMap ℚ PencilSource c)≤1
    refine ⟨rfl,?_⟩
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) c]
    exact secondAdic_base_le_one q _
  obtain ⟨hca,hcb,hcd,hcf,hcg,hcx,_,_,_,hcs,hcr⟩ := second_original_colors
  have hZ : g.Good Z := finite_high_section_zero_good g hrat hy hY z
    (show w.a.snd=0 ∧ V w.a.fst≤V A from ⟨hca,ha⟩)
    (show w.b.fst=0 ∧ V w.b.snd≤V B from ⟨hcb,hb⟩)
    (show w.d.snd=0 ∧ V w.d.fst≤1 from ⟨hcd,hd⟩)
    (show w.f.snd=0 ∧ V w.f.fst≤V A from ⟨hcf,hf⟩)
    (show w.g.fst=0 ∧ V w.g.snd≤V B from ⟨hcg,hg⟩) rfl
  have hW : g.Good W := (finite_high_graded_div g hy (section_center Y z) hY hZ).1
  have h4 : (W.coeff 4).snd=0 ∧ V (W.coeff 4).fst≤1 := hW 4
  have h5 : V (W.coeff 5).snd≤V B := (hW 5).2
  have h6 : V (W.coeff 6).fst≤V A := (hW 6).2
  have hE : 3*e.snd=secondOriginalEvenRow.x*secondFiniteActualH.snd := by
    have h := congrArg TrivSqZeroExt.snd actual_second_mixed_top
    change 3*(hOf Y Z).snd+0*(hOf Y Z).fst=secondFiniteActualH.snd at h
    change 3*(w.x.fst*(hOf Y Z).snd+w.x.snd*(hOf Y Z).fst)=w.x.fst*secondFiniteActualH.snd
    rw [show w.x.snd=0 from hcx,←h]
    ring
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  rw [←hE,map_mul,h3,one_mul] at he
  have hη : V (e.snd*(W.coeff 4).fst) < M := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h4.2).trans_lt he
  have hS : V (2*w.s.fst*(W.coeff 5).snd)<M := by
    rw [map_mul,map_mul,h2,one_mul]
    exact (mul_le_mul_of_nonneg_left h5 zero_le).trans_lt (mul_lt_mul_of_pos_right hs hk)
  have hR : V (2*w.r.snd*(W.coeff 6).fst)<M := by
    rw [map_mul,map_mul,h2,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right h6 zero_le).trans_lt (mul_lt_mul_of_pos_left hr hp)

  have hsum : secondFiniteActualH0 = P.coeff 7+2*x.s*W.coeff 5+2*x.r*W.coeff 6-e*W.coeff 4 := by
    have h₁ := shifted_P7 hy x
    have h₂ := zero_section_shifts hy x
    change P.coeff 7=(pOf Y (sectionT Y x)).coeff 7-2*x.s*(vOf Y (sectionT Y x)).coeff 5-
      2*x.r*(vOf Y (sectionT Y x)).coeff 6 at h₁
    rw [h₂.2.1,h₂.2.2.2.2] at h₁
    change P.coeff 7=secondFiniteActualH0+e*W.coeff 4-2*x.s*W.coeff 5-2*x.r*W.coeff 6 at h₁
    linear_combination -h₁
  have h := congrArg TrivSqZeroExt.snd hsum
  change secondFiniteActualH0.snd = (P.coeff 7).snd+
    (2*w.s.fst*(W.coeff 5).snd+(2*w.s.snd+0*w.s.fst)*(W.coeff 5).fst)+
    (2*w.r.fst*(W.coeff 6).snd+(2*w.r.snd+0*w.r.fst)*(W.coeff 6).fst)-
    (e.fst*(W.coeff 4).snd+e.snd*(W.coeff 4).fst) at h
  simp only [show w.s.snd=0 from hcs,show w.r.fst=0 from hcr,h4.1,zero_mul,mul_zero,add_zero,zero_add] at h
  rw [h]
  exact V.map_sub_lt (V.map_add_lt (V.map_add_lt hv hS) hR) hη

#print axioms second_constant_intercept

end
end MultiplicationBudget.BReflection.Semilinear

