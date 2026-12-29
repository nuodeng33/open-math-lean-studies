import HalfCurve
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis

noncomputable section
open Finset StructureCompetition
namespace HalfTest

variable {ι : Type} [Fintype ι]

theorem functional (U : Submodule ℝ (ι → ℝ)) (hU : U < ⊤) :
    ∃ x : ι → ℝ, totalAbs x univ = 6 ∧ ∀ z ∈ U, ∑ i, x i * z i = 0 := by
  obtain ⟨f,hf,hk⟩ := U.exists_le_ker_of_lt_top hU
  let v : ι → ℝ := fun i => f (Pi.basisFun ℝ ι i)
  have formula (z : ι → ℝ) : ∑ i, v i * z i = f z := by
    have e := congrArg f ((Pi.basisFun ℝ ι).sum_repr z)
    simpa only [v,map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,mul_comm] using e
  have hp : 0 < totalAbs v univ := by
    refine lt_of_le_of_ne (cell_nonneg _ _) (fun e => hf ?_)
    have hev : ∀ i, v i = 0 := by
      intro i
      have a := (Finset.sum_eq_zero_iff_of_nonneg (s := univ)
        (fun i _ => abs_nonneg (v i))).mp e.symm i (mem_univ i)
      exact abs_eq_zero.mp a
    ext z
    simp [← formula,hev]
  refine ⟨fun i => 6/totalAbs v univ * v i,?_,?_⟩
  · have hn : 0 ≤ 6/totalAbs v univ := by positivity
    unfold totalAbs at hn hp ⊢
    simp only [abs_mul,abs_of_nonneg hn,← Finset.mul_sum]
    exact div_mul_cancel₀ _ hp.ne'
  · intro z hz
    simp only [mul_assoc,← Finset.mul_sum,formula,LinearMap.mem_ker.mp (hk hz),mul_zero]

def Proper (S : Set (V ι)) : Prop :=
  ∃ U : Submodule ℝ (ι → ℝ), U < ⊤ ∧ ∀ z ∈ S, (fun i => (z i).re) ∈ U

theorem getNormal {S : Set (V ι)} (h : Proper S) : ∃ x, Normal S x := by
  obtain ⟨U,hU,hz⟩ := h
  obtain ⟨x,hx,h⟩ := functional U hU
  exact ⟨x,hx,fun z hg => h _ (hz z hg)⟩

end HalfTest
