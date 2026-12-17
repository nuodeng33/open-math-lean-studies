module

public import Transformer.Landscape.Lojasiewicz.AnalyticMonomialCharts

@[expose] public section
open Set InnerProductSpace

theorem exactEuclideanAnalyticSlope :
    ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      AnalyticAt ℝ F x →
      ∃ α C : ℝ, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
        0 < α ∧ α < 1 ∧ 0 < C ∧ IsOpen U ∧ x ∈ U ∧
          ∀ y ∈ U, |F y-F x|^α ≤ C*‖gradient F y‖ := by
  intro n F x h
  exact Transformer.Landscape.Lojasiewicz.analytic_gradient_inequality F x h

#print axioms Transformer.Landscape.Lojasiewicz.analytic_gradient_inequality
#print axioms exactEuclideanAnalyticSlope
