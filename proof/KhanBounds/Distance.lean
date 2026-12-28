module

public import KhanBounds.Large

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

open AlgebraicBoundary

variable {m r : ℕ}

/-- The obstruction persists on the entire same-degree Euclidean closure. -/
theorem closed_identity (hm : 14 ≤ m) (hr : m*(m-1) ≤ r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ closure (exactOutputs m r), MvPolynomial.aeval v q = 0 := by
  obtain ⟨q,hq,van⟩ := rational_obstruction hm hr
  let p := MvPolynomial.map (algebraMap ℚ ℝ) q
  have sub : exactOutputs m r ⊆ {v | MvPolynomial.eval v p = 0} := by
    intro v hv
    change MvPolynomial.eval v (MvPolynomial.map _ q) = 0
    rw [MvPolynomial.eval_map]
    exact van _ hv
  have hc := isClosed_eq (MvPolynomial.continuous_eval p) (continuous_const (y := (0:ℝ)))
  refine ⟨q,hq,fun v hv => ?_⟩
  have eq : MvPolynomial.eval v (MvPolynomial.map (algebraMap ℚ ℝ) q) = 0 :=
    closure_minimal sub hc hv
  rwa [MvPolynomial.eval_map] at eq

theorem nowhere_dense (hm : 14 ≤ m) (hr : m*(m-1) ≤ r) :
    interior (closure (exactOutputs m r)) = ∅ := by
  obtain ⟨q,hq,van⟩ := closed_identity hm hr
  by_contra ne
  apply hq
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_zero]
  apply Dimension.zero_of_vanish_on_open _ isOpen_interior (Set.ne_empty_iff_nonempty.mp ne)
  intro v hv
  rw [MvPolynomial.eval_map]
  exact van _ (interior_subset hv)

theorem separation {v : Fin (r+1) → ℝ} (miss : v ∉ closure (exactOutputs m r)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ exactOutputs m r, ε ≤ dist v w := by
  rw [Metric.mem_closure_iff] at miss
  push Not at miss
  obtain ⟨ε,hε,le⟩ := miss
  exact ⟨ε,hε,fun w hw => by simpa only [dist_comm] using le w hw⟩

theorem independent_separation (hm : 14 ≤ m) (hr : m*(m-1) ≤ r)
    {v : Fin (r+1) → ℝ} (hi : AlgebraicIndependent ℚ v) :
    v (Fin.last r) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ exactOutputs m r, ε ≤ dist v w := by
  obtain ⟨q,hq,van⟩ := closed_identity hm hr
  exact ⟨hi.ne_zero _,separation (fun hit => hq (algebraicIndependent_iff.mp hi q (van _ hit)))⟩

theorem some_separation (hm : 14 ≤ m) (hr : m*(m-1) ≤ r) :
    ∃ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ exactOutputs m r, ε ≤ dist v w := by
  have bad : ¬ DenseAt m r := fun h => hr.not_gt (noIdentity_lt hm (of_dense h))
  unfold DenseAt at bad
  push Not at bad
  obtain ⟨v,hv,miss⟩ := bad
  exact ⟨v,hv,separation miss⟩

end
end MultiplicationBudget.KhanBounds
