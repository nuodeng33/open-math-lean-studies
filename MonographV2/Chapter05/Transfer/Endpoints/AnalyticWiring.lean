import SegmentTransfer.Endpoint
import SegmentTransfer.AnalyticSection
import SegmentTransfer.AllDegree

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
open Filter Circuit Polynomial AlgebraicBoundary

/-- A single regular schedule at the computed length. For all target
coefficients its parameter map and final readout scale are real analytic,
and the raw products always obey the same cap. -/
def AnalyticWiring (m : ℕ) : Prop :=
  ∃ k n : ℕ, ∃ (e : Fin k) (p : (Param (Fin k))[X]), n≤m ∧
    Regular (Segment.degree m) n e p ∧ AnalyticRealization (Segment.degree m) n e p

theorem analytic_wiring_eventually : ∀ᶠ m : ℕ in atTop, AnalyticWiring m := by
  filter_upwards [wired_eventually] with m h
  obtain ⟨k,n,e,p,hn,reg⟩ := h
  exact ⟨k,n,e,p,hn,reg,analytic_of_regular reg⟩

theorem exact_chain_eventually :
    ∀ᶠ m : ℕ in atTop, Segment.degree m ≤ d_capped m ∧ d_capped m ≤ d_all m ∧ d_all m ≤ d m :=
  through_eventually.mono fun m hm => ⟨(d_capped_greatest m).2 hm,exact_boundary_order m⟩

#print axioms analytic_wiring_eventually
#print axioms exact_chain_eventually
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
