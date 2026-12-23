module

public import SignCompetition.Gaps

/-! Fixing the graph separately at each budget preserves the entire
pointwise cost problem. Fixing a finite budget uniformly down to zero
gap is a different request and is impossible below error one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set SignBudget

namespace SignCompetition

theorem budget_set (δ ε : ℝ) :
    {m : ℕ | ∃ z : Params m, Fits (program m z) δ ε} =
      {m : ℕ | ∃ p, Feasible m p ∧ Fits p δ ε} := by
  ext m
  exact Set.ext_iff.mp (program_errors m δ) ε

theorem no_uniform_budget (M : ℕ) {ε : ℝ} (he : ε < 1) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ p, Feasible M p → ¬ Fits p δ ε := by
  by_contra! hall
  have h : sSup (MF01.optimal M '' Ioo (0 : ℝ) 1) ≤ ε := by
    apply csSup_le ((nonempty_Ioo.mpr zero_lt_one).image _)
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨p, hp, hf⟩ := hall δ hδ
    rw [MF01.optimal_eq M hδ.1 hδ.2]
    exact E_le hp hf
  exact he.not_ge ((full_interval M).1 ▸ h)

end SignCompetition
