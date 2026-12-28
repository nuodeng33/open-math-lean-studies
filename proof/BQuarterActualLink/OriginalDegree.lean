module
public import BGenericSquare.Geometry
public import AffineB.Main

@[expose] public section
namespace MF25.BGenericSquare
open MultiplicationBudget
noncomputable section

def originalFpoly : Fin 31 → P 31 := AffineB.φ

theorem originalF_independent : AlgebraicIndependent ℚ originalFpoly := AffineB.dominant

theorem originalF_degree_eq_N : Module.finrank (K originalFpoly) (L 31) = OrderedB.N := by
  rw [K_eq]
  exact AffineB.exact_degree

#print axioms originalF_degree_eq_N
end
end MF25.BGenericSquare
