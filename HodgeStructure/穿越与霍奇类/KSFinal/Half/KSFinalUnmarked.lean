import KSFinalPlaneMetric

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


abbrev O := Module.End ℚ QMat


/-- Free coefficient maps, omitting every use of the marked direction. -/
def plainLetters : Set O :=
  {P | P = (adjoint χ skew).ρ ∨ P = (tr ℚ KSFull.C).smulRight 1 ∨
    ∃ z ∈ multiplicity,
      (P = LinearMap.mulLeft ℚ z ∨ P = LinearMap.mulRight ℚ z)}

def plain := Algebra.adjoin ℚ plainLetters

/-- Arbitrarily many uses of the unmodified invariant four-form. -/
def unmarked := Algebra.adjoin ℚ (insert (measure χ skew observedQ) plainLetters)

theorem plain_le : plain ≤ unmarked :=
  Algebra.adjoin_mono (Set.subset_insert _ _)

def preserves (u : QMat) : Subalgebra ℚ O where
  carrier := {A | ∀ z ∈ multiplicity, ∃ t ∈ multiplicity, A (u*z) = u*t}
  add_mem' := by
    intro P Q hp hq z hz
    obtain ⟨b,hb,hb'⟩ := hp z hz
    obtain ⟨c,hc,hc'⟩ := hq z hz
    exact ⟨b+c,multiplicity.add_mem hb hc,by rw [LinearMap.add_apply,hb',hc',mul_add]⟩
  mul_mem' := by
    intro P Q hp hq z hz
    obtain ⟨b,hb,hb'⟩ := hq z hz
    obtain ⟨c,hc,hc'⟩ := hp b hb
    exact ⟨c,hc,by rw [mul_apply_eq_comp,hb',hc']⟩
  one_mem' := by
    intro z hz
    exact ⟨z,hz,rfl⟩
  zero_mem' := by
    intro _ _
    exact ⟨0,multiplicity.zero_mem,(mul_zero _).symm⟩
  algebraMap_mem' := by
    intro a z hz
    refine ⟨a • z,multiplicity.smul_mem hz a,?_⟩
    rw [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,one_apply_eq_self,mul_smul_comm]

structure AxisInput (u : QMat) : Prop where
  fixed : (adjoint χ skew).ρ u = u
  central : ∀ z ∈ multiplicity, u*z=z*u
  vanishes : ∀ z ∈ multiplicity, tr ℚ KSFull.C (u*z) = 0
  projected : allAxes u = u

theorem table_self (i : Axis) : (adjoint χ skew).ρ (table.E i) = table.E i :=
  (adjoint_fixed χ skew _).mpr (compatible one_ne_zero i)

theorem input_of_axis (i : Axis) : AxisInput (table.E i) := by
  have h1 : tr ℚ KSFull.C 1 = (32:ℕ) := by
    change (1 : QMat).trace = _
    rw [Matrix.trace_one]
    norm_num [KSFull.C]
  have hv : tr ℚ KSFull.C 1 ≠ 0 := by rw [h1];norm_num
  have hh (z : QMat) (hz : z ∈ multiplicity) (k : Axis) := (table.mem_Z z).mp hz k
  refine ⟨table_self i,fun z hz => (table.τ_fixed i z).mp (hh _ hz i),?_,
      table.proj_letter _ Matrix.trace_mul_comm hv i⟩
  intro z hz
  obtain ⟨k,hk⟩ := exists_ne i
  apply table.trace_odd (tr ℚ KSFull.C) Matrix.trace_mul_comm k
  rw [table.τ_mul,table.τ_letter,ite_eq_right hk,hh z hz,neg_mul]

theorem plus_input : AxisInput plus := by
  obtain ⟨ha,hb,hc,hd⟩ := input_of_axis 0
  obtain ⟨he,hf,hg,hh⟩ := input_of_axis 1
  unfold plus north south
  exact ⟨by rw [map_add,ha,he],fun z hz => by rw [add_mul,mul_add,hb z hz,hf z hz],
    fun z hz => by rw [add_mul,map_add,hc z hz,hg z hz,add_zero],by rw [map_add,hd,hh]⟩

theorem minus_input : AxisInput minus := by
  obtain ⟨ha,hb,hc,hd⟩ := input_of_axis 0
  obtain ⟨he,hf,hg,hh⟩ := input_of_axis 1
  unfold minus north south
  exact ⟨by rw [map_sub,ha,he],fun z hz => by rw [sub_mul,mul_sub,hb z hz,hf z hz],
    fun z hz => by rw [sub_mul,map_sub,hc z hz,hg z hz,sub_zero],by rw [map_sub,hd,hh]⟩

end Actual

end
end KSFinal
