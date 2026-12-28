module

public import MatrixCertificates.Degree30Conclusion
public import MatrixCertificates.MultiplicationThirtyCertified
public import MatrixCertificates.MultiplicationLower

@[expose] public section

namespace MultiplicationBudget
open Polynomial

/-- Every real polynomial of degree exactly 30 has a six-product evaluation.
All real scalar linear combinations are free; the inputs are 1 and X. -/
theorem six_products_cover_degree_thirty (p : ℝ[X]) (hp : p.natDegree = 30) :
    Computes (inputs ℝ) 6 p :=
  Degree30.coverage_from_chart Degree30.all_near_monomial p hp

/-- The minimum cost is six for each individual polynomial of degree thirty. -/
theorem minimal_cost_degree_thirty (p : ℝ[X]) (hp : p.natDegree = 30) :
    Computes (inputs ℝ) 6 p ∧ ∀ k, Computes (inputs ℝ) k p → 6 ≤ k :=
  ⟨six_products_cover_degree_thirty p hp, fun _ prog => six_le_gates_of_degree_thirty hp prog⟩

end MultiplicationBudget

#print axioms MultiplicationBudget.six_products_cover_degree_thirty
#print axioms MultiplicationBudget.minimal_cost_degree_thirty
