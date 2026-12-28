import SupportMenu
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open StructureCompetition SupportChoice Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace OrbitBudget
variable {I G J : Type} [Fintype I] [Fintype G] [Fintype J]
abbrev V (I : Type) [Fintype I] := EuclideanSpace ℂ I
abbrev Batch (I J : Type) [Fintype I] [Fintype J] := PiLp 2 (fun _ : J => V I)

/-- All columns are read from one and the same orbit line. -/
def panel (J : Type) [Fintype J] (u : V I) : Submodule ℂ (Batch I J) where
  carrier := {x | ∀ j, x j ∈ ℂ ∙ u}
  zero_mem' _ := (ℂ ∙ u).zero_mem
  add_mem' ha hb j := (ℂ ∙ u).add_mem (ha j) (hb j)
  smul_mem' c _ ha j := (ℂ ∙ u).smul_mem c (ha j)

def energy (u : V I) (x : Batch I J) : ℝ := ∑ j, ‖⟪u, x j⟫_ℂ‖ ^ 2

theorem norm_col {u : V I} (h : ∀ i, ‖u i‖ = 1) :
    ‖u‖ ^ 2 = (Fintype.card I : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq, h]

theorem dist_col [Nonempty I] {u : V I} (h : ∀ i, ‖u i‖ = 1) (v : V I) :
    dist v ((ℂ ∙ u).starProjection v) ^ 2 =
      ‖v‖ ^ 2 - ‖⟪u,v⟫_ℂ‖ ^ 2 / (Fintype.card I : ℝ) := by
  have he := (ℂ ∙ u).norm_sq_eq_add_norm_sq_starProjection v
  rw [Submodule.starProjection_orthogonal_val] at he
  have hn : ‖(ℂ ∙ u).starProjection v‖ ^ 2 =
      ‖⟪u,v⟫_ℂ‖ ^ 2 / (Fintype.card I : ℝ) := by
    rw [Submodule.starProjection_singleton, norm_smul, norm_div, mul_pow,
      RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), norm_col h]
    have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
    field_simp
  rw [dist_eq_norm, ← hn]
  linarith

theorem panel_error [Nonempty I] {u : V I} (h : ∀ i, ‖u i‖ = 1) (x : Batch I J) :
    Metric.infDist x (panel J u : Set (Batch I J)) =
      Real.sqrt (‖x‖ ^ 2 - energy u x / (Fintype.card I : ℝ)) := by
  let y : Batch I J := WithLp.toLp 2 fun j => (ℂ ∙ u).starProjection (x j)
  have hy : y ∈ panel J u := fun j => ((ℂ ∙ u).orthogonalProjectionOnto (x j)).property
  have he : dist x y ^ 2 = ‖x‖ ^ 2 - energy u x / (Fintype.card I : ℝ) := by
    rw [PiLp.dist_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    unfold energy
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => dist_col h (x j)
  rw [← he, Real.sqrt_sq dist_nonneg]
  refine le_antisymm (Metric.infDist_le_dist_of_mem hy)
    ((Metric.le_infDist ⟨y, hy⟩).mpr ?_)
  intro z hz
  apply le_of_sq_le_sq _ dist_nonneg
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg ?_ _
  change dist (x j) ((ℂ ∙ u).starProjection (x j)) ≤ _
  rw [Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem (hz j)

end OrbitBudget
