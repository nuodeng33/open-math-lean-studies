module

public import SignCompetition.Presentations
public import SignCompetition.Profile

/-!
Select a *single* component for the uniform objective. The components
are always computed from the full polynomial on [-1,1], regardless of
the set of gaps in the later optimization.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology SignBudget StructureCompetition SemiGeometry

namespace SignCompetition
variable {m : ℕ} {Q : Type*} [TopologicalSpace Q] {q : Q → Params m}

abbrev Branch (q : Q → Params m) :=
  ConnectedComponents (robustLocus (finiteOutput m 0 ∘ q))

def branchWeights (q : Q → Params m) (c : Branch q) : Set (Params m) :=
  q '' componentSet (finiteOutput m 0 ∘ q) c

theorem branch_nonempty (q : Q → Params m) (c : Branch q) :
    (branchWeights q c).Nonempty :=
  (componentSet_nonempty _ _).image _

/-- P0's finite closed cover in the exact uniform norm. The closure is
taken *after* choosing a single branch. -/
theorem presented_approximation (hq : Presents id q) (z : Params m) :
    ∃ c : Branch q, output m 0 z ∈ closure (output m 0 '' branchWeights q c) := by
  have ht := (presented_cover (f := finiteOutput m 0) (poly_output m 0) hq).2.2
  have hz := subset_closure (mem_range_self (f := finiteOutput m 0) z)
  rw [← ht] at hz
  obtain ⟨c, hc⟩ := mem_iUnion.mp hz
  refine ⟨c, ?_⟩
  rw [output_comp, image_comp, branchWeights, ← image_comp (finiteOutput m 0) q]
  exact mem_closure_image continuous_subtypeVal.continuousAt hc

theorem value_of_approximation {A : Set (Params m)} {a : ℝ} (ha : 0 ≤ a)
    {z : Params m}
    (hz : output m 0 z ∈ closure (output m 0 '' A)) :
    value A a ≤ dist (goal a) (output m a z) := by
  apply le_of_forall_pos_lt_add
  intro η hη
  obtain ⟨_, ⟨w, hw, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp hz η hη
  have hd : dist (output m a z) (output m a w) < η :=
    (Four.restrict_dist ha (output m 0 z) (output m 0 w)).trans_lt ht
  exact ((Metric.infDist_le_dist_of_mem (mem_image_of_mem (output m a) hw)).trans
    (dist_triangle (goal a) (output m a z) (output m a w))).trans_lt
    (add_lt_add_right hd _)

/-- The full infimum is realized as one component's infimum. This does
not require the existence of an optimal program in that component. -/
theorem best_branch (hq : Presents id q) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c : Branch q, value (branchWeights q c) a = E m a := by
  obtain ⟨hf, hn, _⟩ := presented_cover (f := finiteOutput m 0) (poly_output m 0) hq
  have : Finite (Branch q) := hf
  have : Nonempty (Branch q) := hn
  obtain ⟨c, _, hc⟩ := Set.exists_min_image (univ : Set (Branch q))
    (fun i => value (branchWeights q i) a) finite_univ univ_nonempty
  refine ⟨c, le_antisymm ?_ ?_⟩
  · rw [← distance_to_programs m a]
    apply (Metric.le_infDist (range_nonempty _)).mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, hi⟩ := presented_approximation hq z
    exact (hc i (mem_univ _)).trans (value_of_approximation ha hi)
  · apply (Metric.le_infDist ((branch_nonempty q c).image _)).mpr
    rintro _ ⟨z, _, rfl⟩
    exact E_le (program_feasible m z) (dist_le_iff.mp le_rfl)

/-- P0 and P1 at arbitrary budget. Fix one robust component upstairs and
one stable component of the original weights. Their choice precedes any
accuracy slack and all individual gaps. -/
theorem uniform_branch {D : Set ℝ} (h : Gaps D) (hq : Presents id q) :
    ∃ c : Branch q, ∃ d : ConnectedComponents (stableCore (finiteOutput m 0)),
      branchWeights q c ⊆ stableComponentSet (finiteOutput m 0) d ∧
      sInf (fixedBounds D (branchWeights q c)) = sSup (MF01.optimal m '' D) ∧
      ∀ ε > sSup (MF01.optimal m '' D), ∃ x ∈ componentSet (finiteOutput m 0 ∘ q) c,
        ∀ δ ∈ D, Fits (program m (q x)) δ ε := by
  have ha : 0 ≤ sInf D := le_csInf h.ne fun _ hδ => (h.valid hδ).1.le
  obtain ⟨c, hc⟩ := best_branch hq ha
  obtain ⟨d, hd, _⟩ :=
    robustComponent_maps_into_stableCore (finiteOutput m 0) hq.1 hq.2.1 c
  refine ⟨c, d, hd, ?_, ?_⟩
  · rw [minimax h (branch_nonempty q c), worst_gap h (branch_nonempty q c), hc,
      (original_minimax m h).2]
  · intro ε he
    rw [(original_minimax m h).2, ← hc] at he
    obtain ⟨_, ⟨x, hx, rfl⟩, hf⟩ := uniform_near h (branch_nonempty q c) he
    exact ⟨x, hx, hf⟩

end SignCompetition
