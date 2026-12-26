module

public import BudgetAsymptotics.Segment
public import BudgetAsymptotics.Quadratic

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section

open AlgebraicBoundary
open Polynomial

/-- Data still required to implement a segment layout. All symbolic
multipliers, the cap on raw products and the rank test are checked by Regular. -/
def Wired (m : ℕ) : Prop :=
  ∃ (k n : ℕ) (e : Fin k) (p : (Circuit.Param (Fin k))[X]),
    n ≤ m ∧ Circuit.Regular (degree m) n e p

theorem Wired.through {m : ℕ} (h : Wired m) : Circuit.Through m (degree m) := by
  obtain ⟨_,_,_,_,hn,h⟩ := h
  exact h.through hn

/-- The quantitative conclusion from a checked symbolic layout. This is a
reduction of the real lower bound, with the outstanding hypothesis explicit. -/
theorem bound_from_wiring :
    ∀ᶠ m : ℕ in atTop, Wired m →
      ((m:ℝ)^2 - (m:ℝ)^2 / (T m+V m+612/1000) ≤ d m) ∧
      ∀ p : ℝ[X], (p.natDegree : ℝ) ≤ (m:ℝ)^2 - (m:ℝ)^2 / (T m+V m+612/1000) →
        ∃ n ≤ m, Computes (inputs ℝ) n p := by
  filter_upwards [degree_deficit] with m h
  intro frame
  have hb : (degree m:ℝ) ≤ d m := by exact_mod_cast frame.through.le_boundary.1
  refine ⟨by linarith [h.2.2],fun p hp => ?_⟩
  have hp' : p.natDegree ≤ degree m := by
    exact_mod_cast (show (p.natDegree:ℝ) ≤ degree m by linarith [h.2.2])
  obtain ⟨n,hn,prog⟩ := frame.through p hp'
  exact ⟨n,hn,prog.computes⟩

end
end MultiplicationBudget.BudgetAsymptotics.Segment
