import FoldPhysical
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Every normalized basic readout with nonzero fold parameter has a
local differentiable section through the given parameters. -/
namespace StructureCompetition.IsolatedGaps.BasicChart
open StructureCompetition StructureCompetition.PencilSelection StructureCompetition.RealProjection
open Polynomial Filter Topology
open scoped Polynomial
noncomputable section

def branch (l : Level) (σ : Side) (c s : ℝ) (y : Space l) :=
  if 0 < s then Real.sqrt (-test l σ c y) else -Real.sqrt (-test l σ c y)

def localChoice (l : Level) (σ : Side) (c s : ℝ) (y : Space l) : Space l :=
  recover l σ (branch l σ c s y) y

variable (l : Level) (σ : Side) (c : ℝ) (x : Space l)

theorem choice_at : localChoice l σ c x.1 (program l σ c x) = x := by
  rw [localChoice,branch,program_test,Real.sqrt_sq_eq_abs]
  split
  next h => rw [abs_of_pos h,recover_program]
  next h => rw [abs_of_nonpos (le_of_not_gt h),neg_neg,recover_program]

theorem choice_smooth (hx : x.1 ≠ 0) :
    ContDiffAt ℝ 1 (localChoice l σ c x.1) (program l σ c x) := by
  have hp : -test l σ c (program l σ c x) ≠ 0 := by
    rw [program_test]
    exact pow_ne_zero _ hx
  have ht : ContDiffAt ℝ 1 (fun y => Real.sqrt (-test l σ c y)) (program l σ c x) :=
    (poly_smooth (test_polynomial l σ c)).contDiffAt.neg.sqrt hp
  have hb : ContDiffAt ℝ 1 (branch l σ c x.1) (program l σ c x) := by
    unfold branch
    split_ifs
    · exact ht
    exact ht.neg
  exact hb.prodMk (pull_smooth l σ).contDiffAt.snd

theorem choice_right (hx : x.1 ≠ 0) :
    program l σ c ∘ localChoice l σ c x.1 =ᶠ[𝓝 (program l σ c x)] id := by
  have hp : 0 < -test l σ c (program l σ c x) := by
    rw [program_test]
    exact sq_pos_of_ne_zero hx
  have hc := (poly_smooth (test_polynomial l σ c)).continuous.neg
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  apply program_recover
  unfold branch
  split_ifs
  · exact Real.sq_sqrt hy.le
  rw [neg_sq]
  exact Real.sq_sqrt hy.le

theorem regular (hx : x.1 ≠ 0) :
    Function.Surjective (fderiv ℝ (program l σ c) x) := by
  have h := (choice_right l σ c x hx).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ ((program_smooth l σ c).differentiable one_ne_zero _)
    ((choice_smooth l σ c x hx).differentiableAt one_ne_zero),
    choice_at,fderiv_id] at h
  intro v
  refine ⟨fderiv ℝ (localChoice l σ c x.1) (program l σ c x) v,?_⟩
  exact DFunLike.congr_fun h v

theorem regular_readout {b : ℝ[X]} (hb : Bare l b) {s : ℝ} (hs : s ≠ 0)
    {y : Space l} (hy : encode l 1 y ∈ family l σ c b s) :
    ∃ u : Space l, u.1 = s ∧ bare l u = b ∧ program l σ c u = y ∧
      Function.Surjective (fderiv ℝ (program l σ c) u) ∧
      localChoice l σ c s y = u ∧ ContDiffAt ℝ 1 (localChoice l σ c s) y ∧
      program l σ c ∘ localChoice l σ c s =ᶠ[𝓝 y] id := by
  obtain ⟨u,rfl,rfl,rfl⟩ := (parameter_exact l σ c y s hb).mp hy
  exact ⟨u,rfl,rfl,rfl,regular l σ c u hs,choice_at l σ c u,
    choice_smooth l σ c u hs,choice_right l σ c u hs⟩

#print axioms regular_readout
end
end StructureCompetition.IsolatedGaps.BasicChart
