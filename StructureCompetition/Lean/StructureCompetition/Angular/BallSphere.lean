module

public import StructureCompetition.Angular.RadialDistance

/-! For each individual menu the worst error on the closed ball equals its worst error on the sphere. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
variable [Nontrivial F] {I : Type*} {S : I → Set F}

theorem ball_sphere (hs : ∀ i, Conical (closure (S i))) (hn : ∀ i, (S i).Nonempty)
    (T : Finset I) (ht : T.Nonempty) :
    menuErr S (closedBall 0 1) T ht=menuErr S (sphere 0 1) T ht := by
  have hb : (closedBall (0:F) 1).Nonempty := nonempty_closedBall.mpr zero_le_one
  have he : (sphere (0:F) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  refine le_antisymm ((menuErr_le_iff S hb T ht _ (isCompact_closedBall ..)).mpr ?_)
    ((menuErr_le_iff S he T ht _ (isCompact_sphere ..)).mpr ?_)
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    have hh : ∃ y∈sphere (0:F) 1, x=‖x‖ • y := by
      by_cases hz : x=0
      · obtain ⟨y,hy⟩ := he
        exact ⟨y,hy,by rw [hz,norm_zero,zero_smul]⟩
      have hu := norm_ne_zero_iff.mpr hz
      refine ⟨‖x‖⁻¹ • x,?_,by rw [smul_inv_smul₀ hu]⟩
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hu]
    obtain ⟨y,hy,eq⟩ := hh
    conv_lhs => rw [eq]
    exact (radial_menu_bound hs hn T ht y (norm_nonneg x)).trans
      ((mul_le_of_le_one_left (menuPointErr_nonneg _ _ _ _) hx).trans
        (menuPointErr_le_menuErr S (isCompact_sphere ..) T ht hy))
  intro x hx
  exact menuPointErr_le_menuErr S (isCompact_closedBall ..) T ht (sphere_subset_closedBall hx)

theorem ball_sphere_W (hs : ∀ i, Conical (closure (S i))) (hn : ∀ i, (S i).Nonempty)
    (j : ℕ) : W S (closedBall 0 1) j=W S (sphere 0 1) j := by
  simp only [W,ball_sphere hs hn]

theorem Homogeneous.ball_sphere {P : Type*} [TopologicalSpace P] {d : ℕ}
    {C : Cone P} {f : P → F} (h : Homogeneous C d f) (j : ℕ) :
    W_M f (closedBall 0 1) j=W_M f (sphere 0 1) j :=
  ball_sphere_W h.closed_output (fun c => (stableComponentSet_nonempty f c).image f) j

end
end StructureCompetition.Angular
