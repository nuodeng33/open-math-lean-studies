module

public import StructureCompetition.Angular.BallSphere

/-! The stable angular criterion on the unit sphere or closed ball of every norm, with the same norm used for approximation. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open Metric

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem meets_unit (e : ℂ ≃L[ℝ] E) : MeetsRays e.toHomeomorph (sphere (0:E) 1) := by
  intro t
  have hp : 0<‖e (ray t)‖ :=
    norm_pos_iff.mpr (fun he => ray_ne t (e.injective (he.trans (map_zero e).symm)))
  refine ⟨_,inv_pos.mpr hp,?_⟩
  change e (‖e (ray t)‖⁻¹ • ray t)∈sphere (0:E) 1
  rw [mem_sphere,dist_zero_right,map_smul,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_norm,inv_mul_cancel₀ hp.ne']

theorem MapData.normed (h : MapData d f φ ν) (e : ℂ ≃L[ℝ] E) :
    (0<W_M (e ∘ f) (sphere (0:E) 1) 1 ↔ AtThreshold φ ν ∧ ShortPieces φ) ∧
    (∀ j, W_M (e ∘ f) (closedBall (0:E) 1) j=W_M (e ∘ f) (sphere (0:E) 1) j) ∧
    W_inf_M (e ∘ f) (sphere (0:E) 1)=0 ∧ W_inf_M (e ∘ f) (closedBall (0:E) 1)=0 := by
  have := e.toLinearEquiv.finiteDimensional
  have := FiniteDimensional.proper ℝ E
  have := e.symm.toEquiv.nontrivial
  have hg : Homogeneous (ambient ℂ) d (e ∘ f) := by
    refine ⟨h.degree,fun t _ x => ?_⟩
    change e (f (t • x))=_
    rw [h.form.scale,map_smul]
    rfl
  have hs := e.surjective.comp h.onto
  have hd : closure ((e ∘ f) '' stableCore (e ∘ f))=univ := h.target_dense e.toHomeomorph
  rw [←show closure (range (e ∘ f))=univ by rw [hs.range_eq,closure_univ]] at hd
  refine ⟨h.criterion e.toHomeomorph (isCompact_sphere ..) (meets_unit e),hg.ball_sphere,?_,?_⟩
  · rw [W_inf_M_eq_target _ _ hd]
    exact onto_target hs (NormedSpace.sphere_nonempty.mpr zero_le_one)
  rw [W_inf_M_eq_target _ _ hd]
  exact onto_target hs (nonempty_closedBall.mpr zero_le_one)

def normChart (N : RealNorm ℂ) : ℂ ≃L[ℝ] WithNorm N :=
  LinearEquiv.toContinuousLinearEquiv
    (show ℂ ≃ₗ[ℝ] WithNorm N from
      { toEquiv := WithNorm.ofX N
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

theorem angular_criterion (h : MapData d f φ ν) (N : RealNorm ℂ) :
    (0<W_M (WithNorm.ofX N ∘ f) (sphere (0:WithNorm N) 1) 1 ↔
      ν=0 ∧ amplitude φ=2*π ∧ ShortPieces φ) ∧
    (∀ j, W_M (WithNorm.ofX N ∘ f) (closedBall (0:WithNorm N) 1) j=
      W_M (WithNorm.ofX N ∘ f) (sphere (0:WithNorm N) 1) j) ∧
    W_inf_M (WithNorm.ofX N ∘ f) (sphere (0:WithNorm N) 1)=0 ∧
    W_inf_M (WithNorm.ofX N ∘ f) (closedBall (0:WithNorm N) 1)=0 := by
  rw [←and_assoc (a := ν=0)]
  exact h.normed (normChart N)

theorem euclidean_criterion (h : MapData d f φ ν) :
    0<W_M f (sphere (0:ℂ) 1) 1 ↔ AtThreshold φ ν ∧ ShortPieces φ :=
  (h.normed (ContinuousLinearEquiv.refl ℝ ℂ)).1

end
end StructureCompetition.Angular
