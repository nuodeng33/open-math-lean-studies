module

public import StructureCompetition.PencilSelection.JetContraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regularity and local uniqueness on the monomial box

ONE-DIRECTION.md §1. The derivative of the iteration has norm at most
one quarter at every interior point. This forces the original row map
to have an invertible derivative there in its real coefficient space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

def targetRadius : ℝ := 1/2^135

variable {p x y : SeedVector} {B : SeedVector →ₗ[ℝ] SeedVector}
  {F : SeedVector → SeedVector}

theorem targetRadius_pos : 0 < targetRadius := by unfold targetRadius;positivity

theorem SeedSystem.hits (h : SeedSystem p B F) (hy : ‖y‖ ≤ targetRadius) :
    ∃ x ∈ Metric.ball p jetRadius, F x = y := by
  have he : ‖B y‖ ≤ jetRadius/2 :=
    (h.bound _).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans
      (by norm_num [targetRadius,jetRadius]))
  obtain ⟨x,hx,hf⟩ := h.preimage he
  exact ⟨x,hx,h.injective hf⟩

theorem SeedSystem.one_to_one (h : SeedSystem p B F) : Set.InjOn F (jetBox p) := by
  intro x hx y hy he
  have hh := h.error _ hx _ hy
  rw [he,sub_self,zero_sub,norm_neg] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))

theorem SeedSystem.derivative (h : SeedSystem p B F) (hx : x ∈ Metric.ball p jetRadius)
    (hd : DifferentiableAt ℝ F x) :
    ‖ContinuousLinearMap.id ℝ SeedVector - B.toContinuousLinearMap.comp (fderiv ℝ F x)‖ ≤ 1/4 := by
  let G := fun z => z-B (F z)
  have hg : LipschitzOnWith (⟨1/4,by norm_num⟩ : NNReal) G (jetBox p) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    change dist (u-B (F u)) (v-B (F v)) ≤ (1/4)*dist u v
    simpa only [jetStep,add_zero] using h.shrink 0 hu hv
  have hh := (hasFDerivAt_id (𝕜 := ℝ) x).sub
    (B.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt)
  exact hh.le_of_lipschitzOn (Metric.closedBall_mem_nhds_of_mem hx) hg

theorem SeedSystem.regular (h : SeedSystem p B F) (hx : x ∈ Metric.ball p jetRadius)
    (hd : DifferentiableAt ℝ F x) : (fderiv ℝ F x).IsInvertible := by
  let D := fderiv ℝ F x
  let L := ContinuousLinearMap.id ℝ SeedVector - B.toContinuousLinearMap.comp D
  have hi : Function.Injective D.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have ht : L v = v := by
      change D v = 0 at hv
      rw [show L v=v-B (D v) from rfl,hv,map_zero,sub_zero]
    have hh := (L.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (h.derivative hx hd) (norm_nonneg v))
    rw [ht] at hh
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

end
end StructureCompetition.PencilSelection
