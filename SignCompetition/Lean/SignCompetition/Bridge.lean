module

public import SignCompetition.Profile

/-!
An end-to-end negative answer for four products. Fix the output on
the full interval once and for all. Neither its topology nor the
chosen component depends on the later choice of test gap.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set SignBudget StructureCompetition
namespace SignCompetition.Four

abbrev full := output 4 0

theorem core_nonempty {b : ℝ} (hb : b < 1) :
    Nonempty (ConnectedComponents (stableCore (output 4 b))) :=
  let ⟨c, _⟩ := (patch_component hb true).exists
  ⟨c⟩

/-- No external density or nonemptiness hypothesis at budget four. -/
theorem minimax_four {D : Set ℝ} (h : Gaps D) :
    let f := output 4 (sInf D)
    Continuous (universalProj f) ∧ Function.Surjective (universalProj f) ∧
    (∀ p, IsConnected (universalProj f ⁻¹' {p})) ∧
    (Continuous (universalSection f) ∧ universalProj f ∘ universalSection f = id) ∧
    ∀ k ≥ 1, W_R (f ∘ universalProj f) {goal (sInf D)} k =
      sSup (MF01.optimal 4 '' D) := by
  have := core_nonempty h.lt
  exact simultaneous 4 h (stable_dense h.lt)

/-- P1's test for every continuous surjection fails at the true MF-01
adaptive error, not just at the error internal to a restricted family. -/
theorem not_intrinsic {D : Set ℝ} (h : Gaps D) {j : ℕ} (hj : 1 ≤ j) :
    let f := output 4 (sInf D)
    ¬ (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Params 4),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))],
      sSup (MF01.optimal 4 '' D) < W_R (f ∘ q) {goal (sInf D)} j) := by
  have := core_nonempty h.lt
  have he := no_surviving_gap 4 (sInf D) hj
  rw [W_inf_M_eq_target _ _ (stable_dense h.lt), W_inf_target,
    image_singleton, csSup_singleton, Metric.infDist_closure, distance_to_programs,
    ← (original_minimax 4 h).2] at he
  exact he

/-- One path-connected set of **actual compiler weights**, stable under
relative output perturbations, suffices for all the loss profiles. -/
theorem explicit_patch (s : Bool) :
    IsPathConnected (patch s) ∧ patch s ⊆ stableCore full ∧ Tracks (patch s) :=
  ⟨path_patch s, patch_stable zero_lt_one s, tracks_of_covers (patch_reflection 0 s)⟩

theorem stable_cover :
    ∃ c : ConnectedComponents (stableCore full),
      Covers 0 (full '' stableComponentSet full c) := by
  obtain ⟨c, hc, _⟩ := patch_component zero_lt_one true
  exact ⟨c, (patch_reflection 0 true).mono (image_mono hc)⟩

theorem stable_tracks :
    ∃ c : ConnectedComponents (stableCore full), Tracks (stableComponentSet full c) := by
  obtain ⟨c, hc⟩ := stable_cover
  exact ⟨c, tracks_of_covers hc⟩

abbrev liftProj := universalProj full

/-- This time take a single robust component in the universal
presentation. Only one continuous surjection is used for all gaps. -/
theorem robust_tracks :
    ∃ c : ConnectedComponents (robustLocus (full ∘ liftProj)),
      Tracks (liftProj '' componentSet (full ∘ liftProj) c) := by
  obtain ⟨c, hc⟩ := stable_cover
  obtain ⟨d, hd⟩ := universal_component_lift_robust full c
  refine ⟨d, tracks_of_covers ?_⟩
  intro u hu
  rw [image_comp] at hd
  change u ∈ closure (full '' universalProj full '' _) ∨
    mirror u ∈ closure (full '' universalProj full '' _)
  rw [hd]
  exact hc u hu

/-- P0 lifts a prescribed component through any open presentation with
connected fibers. Both the component and its entire weight image lift. -/
theorem transport {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y) (q : Z → X) (hc : Continuous q)
    (ho : IsOpenMap q) (hs : Function.Surjective q) (hf : ∀ x, IsConnected (q ⁻¹' {x}))
    (c : ConnectedComponents (robustLocus f)) :
    ∃ d : ConnectedComponents (robustLocus (f ∘ q)),
      q '' componentSet (f ∘ q) d = componentSet f c := by
  obtain ⟨x, hx⟩ := componentSet_nonempty f c
  obtain ⟨z, rfl⟩ := hs x
  have hz : z ∈ robustLocus (f ∘ q) := by
    rw [theorem2_robustLocus_comp f hc ho hs]
    exact componentSet_subset_robustLocus f c hx
  let d : ConnectedComponents (robustLocus (f ∘ q)) := ConnectedComponents.mk ⟨z, hz⟩
  obtain ⟨c', h⟩ := component_surj_of_connected_fibers f hc ho hs hf d
  have hx' : q z ∈ componentSet f c' := h ▸ mem_image_of_mem q
    (show z ∈ componentSet (f ∘ q) d from ⟨hz, rfl⟩)
  have he : c' = c := by
    by_contra hn
    exact Set.disjoint_left.mp (componentSet_disjoint_of_ne f hn) hx' hx
  exact ⟨d, he ▸ h⟩

/-- P0 and P1 together, with the order of quantifiers explicit.
The refinement may keep arbitrary connected passive data. -/
theorem robust_all_gaps {Q : Type*} [TopologicalSpace Q] (q : Q → universalSpace full)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hf : ∀ x, IsConnected (q ⁻¹' {x})) :
    ∃ c : ConnectedComponents (robustLocus ((full ∘ liftProj) ∘ q)),
      let A := (liftProj ∘ q) '' componentSet ((full ∘ liftProj) ∘ q) c
      Tracks A ∧ (∀ δ ∈ Ioo (0 : ℝ) 1, value A δ = MF01.optimal 4 δ) ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ ε > E 4 δ, ∃ z ∈ A, MF01.worst (program 4 z) δ < ε) := by
  obtain ⟨d, hd⟩ := robust_tracks
  obtain ⟨c, h⟩ := transport (full ∘ liftProj) q hc ho hs hf d
  refine ⟨c, ?_⟩
  dsimp only
  rw [image_comp, h]
  exact ⟨hd, fun _ hδ => hd.exact_value hδ.1 hδ.2,
    fun _ hδ _ he => hd.strict hδ.1 hδ.2 he⟩

end SignCompetition.Four
