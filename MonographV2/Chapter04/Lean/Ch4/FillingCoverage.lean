import Prop47Dominance
import Ch4.Dense
import Ch4.LiteralSphere

/-! The framed and unframed filling tests on the actual compact union. -/
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
noncomputable section
set_option maxRecDepth 1800

theorem filling_forces_full_coverage (h : FramedBounds ∨ UnframedBounds) : FullCoverage := by
  rw [fullCoverage_iff_actual]
  rcases h with h|⟨F,hc,hΩ,hB⟩
  · obtain ⟨x,hx,hfill⟩ := framed_iff.mp h
    exact prop47_original_framed_closed_dominant x hx hfill
  exact prop47_original_unframed_closed_dominant F hc hΩ hB

#print axioms filling_forces_full_coverage
end
end MultiplicationBudget.DropUnion
