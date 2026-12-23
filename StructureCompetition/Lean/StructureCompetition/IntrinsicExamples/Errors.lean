module

public import StructureCompetition.IntrinsicExamples.Components

/-! The two robust component outputs realize the two-strategy values, for the very same compact targets. -/
@[expose] public section
namespace StructureCompetition.IntrinsicExamples
open Set Filter Topology RealProjection
open scoped Classical
noncomputable section

theorem targets_compact : IsCompact targets :=
  ((Set.finite_singleton (1 : ℝ)).insert (-1)).isCompact

theorem targets_live : targets.Nonempty := ⟨1,by simp [targets]⟩

theorem half_menus :
    (∀ j ≥ 1, W_R forget targets j = W half targets j) ∧
      W_inf_R forget targets = W_inf half targets := by
  obtain ⟨e,h⟩ := actual_sheets
  let S := fun c => forget '' componentSet forget c
  let _ : Nonempty (ConnectedComponents (robustLocus forget)) := ⟨e false⟩
  have eq (b : Bool) : S (e b) = half b := (h b).2
  have live (c) : (S c).Nonempty := (componentSet_nonempty forget c).image _
  have live' (b) : (half b).Nonempty := (eq b) ▸ live (e b)
  apply W_eq_of_mutual_domination S half targets_compact targets_live live live'
  · intro c
    obtain ⟨b,rfl⟩ := e.surjective c
    exact ⟨b,closure_mono (eq b).subset⟩
  intro b
  exact ⟨e b,closure_mono (eq b).symm.subset⟩

theorem upstairs_adaptive : W_inf_R forget targets = 0 := by
  let S := fun c => forget '' componentSet forget c
  have all : globalClosure S = univ := by
    unfold globalClosure S
    rw [←image_iUnion,iUnion_componentSet,forget_full,image_univ,
      forget_properties.2.2.range_eq,closure_univ]
  refine le_antisymm ?_ (W_inf_nonneg S targets_compact targets_live)
  change W_inf S targets ≤ 0
  unfold W_inf
  rw [all]
  apply csSup_le (targets_live.image _)
  rintro _ ⟨x,_,rfl⟩
  exact (Metric.infDist_zero_of_mem (mem_univ x)).le

theorem upstairs_fixed : W_R forget targets 1 = 1/2 :=
  (half_menus.1 1 le_rfl).trans open_surjective_counterexample.2.2.2.2

theorem upstairs_two : W_R forget targets 2 = 0 := by
  rw [half_menus.1 2 (by decide)]
  have live (b : Bool) : (half b).Nonempty := by
    cases b <;> exact ⟨0,by norm_num [half]⟩
  refine le_antisymm ?_ ((W_inf_nonneg _ targets_compact targets_live).trans
    (W_inf_le_W half targets_compact targets_live live (by decide)))
  refine (W_le_menuErr half targets_compact targets_live Finset.univ
    Finset.univ_nonempty (by decide)).trans ?_
  rw [menuErr_le_iff _ targets_live _ _ _ targets_compact]
  intro x _
  obtain ⟨z,rfl⟩ := forget_properties.2.2 x
  obtain ⟨b,hb⟩ := sheets_exhaust z
  have mem : forget z ∈ half b := by rw [←sheet_image];exact mem_image_of_mem forget hb
  apply (Finset.inf'_le _ (Finset.mem_univ b)).trans
  exact (Metric.infDist_zero_of_mem (subset_closure mem)).le

end
end StructureCompetition.IntrinsicExamples
