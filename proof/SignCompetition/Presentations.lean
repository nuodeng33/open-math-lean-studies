module

public import SignCompetition.Geometry
public import StructureCompetition.SemiGeometry.Minima

/-!
The simultaneous minimum over semialgebraic presentations in P1 has
its literal MF-01 value. For arbitrary continuous surjections, the
universal projection still refutes survival of a strict advantage.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology StructureCompetition RealProjection SemiGeometry SignBudget

namespace SignCompetition

section Polynomial
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

theorem identity_presents : Presents (id : E → E) id :=
  presents_of_graph continuous_id Function.surjective_id IsEmbedding.id
    (graph_id (PMap.id (E := E)))

/-- These assertions apply to every continuous semialgebraic presentation
of the full coefficient data. -/
theorem presented_cover {Q : Type*} [TopologicalSpace Q] {q : Q → E}
    (hf : PMap f) (hq : Presents id q) :
    Finite (ConnectedComponents (robustLocus (f ∘ q))) ∧
    Nonempty (ConnectedComponents (robustLocus (f ∘ q))) ∧
    (⋃ c, closure ((f ∘ q) '' componentSet (f ∘ q) c)) = closure (range f) := by
  obtain ⟨hc, hs, _, b, hb, hg⟩ := hq
  have h := diagram_comp (q := q) Function.injective_id (graph_id hf) hg
  have : Nonempty Q := ⟨(hs 0).choose⟩
  have hcont := (pmap_continuous hf).comp hc
  refine ⟨robust_finite hb h, robust_nonempty hb hcont h, ?_⟩
  exact (closed_cover hb hcont h).trans (congrArg closure (range_comp_of_surjective f hs))

theorem presented_minimum (hf : PMap f) (x : F) {j : ℕ} (hj : 1 ≤ j) :
    let v := Metric.infDist x (range f)
    Presents id (universalProj f) ∧
    W_R (f ∘ universalProj f) {x} j = v ∧
    W_M (f ∘ universalProj f) {x} j = v ∧
    IsLeast (robustCosts id f {x} j) v ∧ IsLeast (stableCosts id f {x} j) v := by
  have hc := pmap_continuous hf
  have hg := graph_id hf
  have := stable_nonempty IsEmbedding.id hc hg
  have he : W_M f {x} j = Metric.infDist x (range f) := by
    rw [stable_one f x hj, (adaptive IsEmbedding.id hc hg {x}).2, W_inf_target,
      image_singleton, csSup_singleton, Metric.infDist_closure]
  obtain ⟨hp, _, _, h⟩ := simultaneous_minimum IsEmbedding.id hc hg
  have ht := h {x} isCompact_singleton (singleton_nonempty _) j hj
  rw [he] at ht
  exact ⟨hp, ht⟩

end Polynomial

/-- Genuine P1 minima over semialgebraic presentations, for any
nonempty family of gaps at any fixed budget. -/
theorem all_minima {D : Set ℝ} (h : Gaps D) (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    let f := finiteOutput m (sInf D)
    let K := {target m (sInf D)}
    let v := sSup (MF01.optimal m '' D)
    Presents id (universalProj f) ∧
    W_R (f ∘ universalProj f) K j = v ∧
    W_M (f ∘ universalProj f) K j = v ∧
    IsLeast (robustCosts id f K j) v ∧ IsLeast (stableCosts id f K j) v := by
  have hmin := presented_minimum (poly_output m (sInf D)) (target m (sInf D)) hj
  dsimp only at hmin ⊢
  rw [finite_value] at hmin
  rw [(original_minimax m h).2]
  exact hmin

/-- The universal quantifier over continuous surjections in STABLE-CORE
fails with the actual MF-01 adaptive benchmark. The original graph
needs no extra hypotheses. As in P1, the comparison ranges over
presentations whose robust locus is nonempty. -/
theorem no_intrinsic_advantage {D : Set ℝ} (h : Gaps D) (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    let f := output m (sInf D)
    ¬ (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Params m),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))],
      sSup (MF01.optimal m '' D) < W_R (f ∘ q) {goal (sInf D)} j) := by
  have := raw_stable_nonempty m (sInf D)
  have he := no_surviving_gap m (sInf D) hj
  rw [W_inf_M_eq_target _ _ (raw_stable_dense m (sInf D)), W_inf_target,
    image_singleton, csSup_singleton, Metric.infDist_closure, distance_to_programs,
    ← (original_minimax m h).2] at he
  exact he

end SignCompetition
