import FixedComponent
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section
set_option autoImplicit false

/-- The strict error threshold is preserved by *every* prescribed component,
in both directions.  It thereby preserves the set of feasible budgets
defined by a strict error threshold when a component is prescribed at each
budget.  No equality-case attainment is postulated. -/
theorem component_strict_threshold_iff {m : ℕ} {x : RawWeights m}
    (hx : x ∈ robustLocus (rawMap m))
    (hinf : ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn (robustLocus (rawMap m)) x)
        = E m δ.val)
    (a : Gap) (b : ℝ) :
    (∃ θ ∈ connectedComponentIn (robustLocus (rawMap m)) x,
        ∃ ε < b, Fits (rawPoly m θ) a.val ε) ↔
      (∃ p : Poly, Feasible m p ∧ ∃ ε < b, Fits p a.val ε) := by
  constructor
  · rintro ⟨θ,_,ε,hε,hfit⟩
    exact ⟨rawPoly m θ, rawPoly_feasible m θ, ε,hε,hfit⟩
  · rintro ⟨p,hp,ε,hε,hfit⟩
    exact component_strict_error hx hinf a ((E_le hp hfit).trans_lt hε)

theorem strict_budget_sets_preserved
    (x : ∀ m : ℕ, RawWeights m)
    (hx : ∀ m, x m ∈ robustLocus (rawMap m))
    (hinf : ∀ m, ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn (robustLocus (rawMap m)) (x m))
        = E m δ.val)
    (a : Gap) (b : ℝ) :
    {m : ℕ | ∃ θ ∈ connectedComponentIn (robustLocus (rawMap m)) (x m),
         ∃ ε < b, Fits (rawPoly m θ) a.val ε} =
    {m : ℕ | ∃ p : Poly, Feasible m p ∧ ∃ ε < b, Fits p a.val ε} := by
  ext m
  exact component_strict_threshold_iff (hx m) (hinf m) a b

end
end MF01.General
