module

public import StructureCompetition.Intrinsic.CubicBands

/-! The actual component menu jumps under a uniformly proper polynomial perturbation. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace TurningCubic
open RealProjection SemiGeometry Metric Presentations

theorem one_component :
    let K : Set ℝ := {-1,1}
    Partition (out 0) (fun _ : Unit => univ) ∧ W_inf_R (out 0) K = 0 ∧ W_R (out 0) K 1 = 0 := by
  intro K
  have hr : robustLocus (out 0) = univ := by
    rw [show out 0 = fun t => t^3 from funext fun _ => by simp [out]]
    exact cubic_zero_robustLocus.2
  have split : Partition (out 0) (fun _ : Unit => univ) :=
    ⟨fun _ => isOpen_univ,fun _ => isConnected_univ,
      fun _ _ h => False.elim (h (Subsingleton.elim _ _)),by rw [hr,iUnion_const]⟩
  obtain ⟨finite,adaptive⟩ := split.errors unit_tests.1 unit_tests.2
  have eq : (fun _ : Unit => out 0 '' univ) = (fun _ => (univ : Set ℝ)) := by
    funext _
    rw [image_univ]
    exact range_eq_univ.mpr (cubic_surjective 0)
  rw [eq] at finite adaptive
  have a : W_inf (fun _ : Unit => (univ : Set ℝ)) K = 0 := by
    rw [W_inf]
    have v : (fun x => infDist x (globalClosure (fun _ : Unit => (univ : Set ℝ)))) =
        (fun _ : ℝ => 0) := by
      funext x
      simp [globalClosure,infDist_zero_of_mem]
    rw [v,unit_tests.2.image_const,csSup_singleton]
  refine ⟨split,adaptive.trans a,(finite 1 le_rfl).trans ?_⟩
  have all := FiniteMenus.single_pool (fun _ : Unit => (univ : Set ℝ)) unit_tests.1 unit_tests.2
  simpa only [iUnion_const] using all.trans a

theorem uniform_jump :
    IsPoly (fun p : ℝ × ℝ => out p.1 p.2) ∧
    (∀ a, IsProperMap (out a) ∧ Function.Surjective (out a)) ∧
    (∀ K : Set ℝ, IsCompact K → ∃ T : Set ℝ, IsCompact T ∧
      ∀ a : ℝ, |a| ≤ 1 → out a ⁻¹' K ⊆ T) ∧
    (let K : Set ℝ := {-1,1}
     W_inf_R (out 0) K = 0 ∧ W_R (out 0) K 1 = 0 ∧
     ∀ a : ℝ, 0 < a → a < 1 → W_inf_R (out a) K = 0 ∧
       W_R (out a) K 1 = 1-2*(Real.sqrt (a/3))^3 ∧ 0 < W_R (out a) K 1) := by
  refine ⟨polynomial,fun a => ⟨proper a,cubic_surjective a⟩,fun _ => uniform_compact 1,
    one_component.2.1,one_component.2.2,fun a ha hb => ?_⟩
  obtain ⟨_,_,_,_,ad,fx,pos⟩ := perturbed ha hb
  exact ⟨ad,fx,pos.trans_eq fx.symm⟩

end TurningCubic

end
end StructureCompetition.Intrinsic
