module

public import SignCompetition.Margins
public import SignCompetition.Selection

/-!
At the budgets where the three MF-01 routes actually apply, one
program in one robust component suffices at each fixed precision,
even after an arbitrary continuous semialgebraic surjection onto
the original weights. The error bound here is strict.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set SignBudget SignBudget.Concrete StructureCompetition SemiGeometry

namespace SignCompetition.Routes

variable {M k : ℕ} {Q : Type*} [TopologicalSpace Q] {q : Q → Params M}

/-- The component, the parameter and the margin precede δ. The robust
locus uses the whole polynomial, fixed independently of all test gaps.
The same weights also lie in a single original stable component. -/
theorem one_branch (hq : Presents id q) (hm : 6+8*k ≤ M) :
    ∃ c : Branch q, ∃ d : ConnectedComponents (stableCore (finiteOutput M 0)),
      branchWeights q c ⊆ stableComponentSet (finiteOutput M 0) d ∧
      ∃ x ∈ componentSet (finiteOutput M 0 ∘ q) c, ∃ ε < accuracy k,
        ∀ δ, Certified M k δ → Fits (program M (q x)) δ ε := by
  obtain ⟨a, ha, hcert, he⟩ := first_gap hm
  obtain ⟨c, hc⟩ := best_branch hq ha.1.le
  obtain ⟨d, hd, _⟩ :=
    robustComponent_maps_into_stableCore (finiteOutput M 0) hq.1 hq.2.1 c
  rw [← hc] at he
  obtain ⟨ε, hε, hε'⟩ := exists_between he
  obtain ⟨_, ⟨x, hx, rfl⟩, hf⟩ := fixed_near (branch_nonempty q c) hε
  exact ⟨c, d, hd, x, hx, ε, hε', fun δ hδ => fits_mono hf ((hcert δ).mp hδ) le_rfl⟩

/-- In particular no extra parameters, data quotient or height
coordinate are needed for this conclusion in the original graph. -/
theorem raw_one_branch (hm : 6+8*k ≤ M) :
    ∃ c : ConnectedComponents (robustLocus (finiteOutput M 0)),
      ∃ z ∈ componentSet (finiteOutput M 0) c, ∃ ε < accuracy k,
        ∀ δ, Certified M k δ → Fits (program M z) δ ε := by
  obtain ⟨c, _, _, z, hz, ε, hε, hf⟩ := one_branch (q := id) identity_presents hm
  exact ⟨c, z, hz, ε, hε, hf⟩

/-- The P1 presentation attaining all menu minima works as well. Its
projection keeps all original coefficient data, has a continuous
section and has connected fibers. -/
theorem universal_one_branch (hm : 6+8*k ≤ M) :
    let f := finiteOutput M 0
    let q := universalProj f
    Presents id q ∧
    (Continuous (universalSection f) ∧ q ∘ universalSection f = id) ∧
    (∀ z, IsConnected (q ⁻¹' {z})) ∧
    ∃ c : Branch q, ∃ d : ConnectedComponents (stableCore f),
      branchWeights q c ⊆ stableComponentSet f d ∧
      ∃ x ∈ componentSet (f ∘ q) c, ∃ ε < accuracy k,
        ∀ δ, Certified M k δ → Fits (program M (q x)) δ ε := by
  have hq := (presented_minimum (poly_output M 0) (target M 0) (le_refl 1)).1
  exact ⟨hq, ⟨continuous_universalSection _, universalProj_comp_section _⟩,
    isConnected_universalProj_fiber _, one_branch hq hm⟩

/-- If the saved setup cost is spent on a varying number of tail
blocks, select one robust weight vector for each affordable index.
This is an indexed family, with no continuity claim about that choice. -/
theorem indexed_robust (M : ℕ) :
    ∃ z : ℕ → Params M, ∀ (n L : ℕ) (δ : ℝ),
      ((2:ℝ)^L)⁻¹ ≤ δ → 5/32 ≤ (5/2)^n*δ → bestCost n L ≤ M →
      let k := (M-bestCost n L)/8
      z k ∈ robustLocus (output M 0) ∧
      ∃ ε < accuracy k, Fits (program M (z k)) δ ε := by
  have aux (j : ℕ) : ∃ w : Params M, 6+8*j ≤ M →
      w ∈ robustLocus (output M 0) ∧ ∃ ε < accuracy j,
        ∀ δ, Certified M j δ → Fits (program M w) δ ε := by
    by_cases h : 6+8*j ≤ M
    · obtain ⟨c, w, hw, ε, he, hf⟩ := raw_one_branch h
      exact ⟨w, fun _ => ⟨by rw [robust_agrees]; exact componentSet_subset_robustLocus _ c hw,
        ε, he, hf⟩⟩
    exact ⟨0, fun hm => False.elim (h hm)⟩
  choose z hz using aux
  refine ⟨z, fun n L δ hd hn hm => ?_⟩
  have hb := bestCost_lower n L
  obtain ⟨hr, ε, he, hf⟩ := hz ((M-bestCost n L)/8) (by omega)
  exact ⟨hr, ε, he, hf δ (certified_best hd hn hm)⟩

end SignCompetition.Routes
