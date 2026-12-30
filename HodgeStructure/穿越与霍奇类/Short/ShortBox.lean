import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def castVec (x : ι → ℤ) : ι → ℝ := fun i => (x i : ℝ)

theorem cube [Nonempty ι] (Z : Matrix ι ι ℝ) (h : 1 ≤ |Z.det|) :
    ∃ (m : ι → ℤ) (x : ι → ℝ), m ≠ 0 ∧ x ∈ Set.Icc (-1) 1 ∧
      Z *ᵥ x = castVec m := by
  let b := Pi.basisFun ℝ ι
  let F := ZSpan.fundamentalDomain b
  let K := Set.Icc (-1 : ι → ℝ) 1
  let f := Z.mulVecLin
  have hf : volume F = 1 := by
    rw [show F = _ from ZSpan.fundamentalDomain_pi_basisFun,Real.volume_pi_Ico]
    simp
  have hv : volume K = 2 ^ finrank ℝ (ι → ℝ) := by
    rw [Real.volume_Icc_pi,finrank_pi]
    norm_num
  have hm : volume F * 2 ^ finrank ℝ (ι → ℝ) ≤ volume (f '' K) := by
    rw [hf,Measure.addHaar_image_linearMap,← hv]
    have hz : 1 ≤ ENNReal.ofReal |LinearMap.det f| := by
      rw [Matrix.det_mulVecLin]
      exact ENNReal.one_le_ofReal.mpr h
    exact mul_le_mul_left hz _
  have hn : ∀ p ∈ f '' K, -p ∈ f '' K := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,⟨neg_le_neg hx.2,by simpa using neg_le_neg hx.1⟩,map_neg _ _⟩
  let _ : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨z,hz,x,hx,hzx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) hn ((convex_Icc (𝕜 := ℝ) _ _).linear_image f)
    (isCompact_Icc.image f.continuous_of_finiteDimensional) hm
  have hp : ∀ i : ι, ∃ v : ℤ, (v : ℝ) = (z.val i) :=
    fun i => (b.mem_span_iff_repr_mem ℤ _).mp z.property i
  choose m hmi using hp
  have he : castVec m = z.val := funext hmi
  refine ⟨m,x,?_,hx,hzx.trans he.symm⟩
  intro h0
  apply hz
  apply Subtype.ext
  rw [← he,h0]
  ext i
  simp [castVec]

end
end TestCost
