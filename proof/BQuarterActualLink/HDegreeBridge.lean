module
public import BReflection.ThreeMapDominance
public import StagesB.Short
public import BQuarterTwist.Quad

@[expose] public section
namespace MF25.BQuarterTwist
open MultiplicationBudget BGenericSquare
noncomputable section

def actualHFamily : Fin 31 → P 31 := StagesB.H MvPolynomial.X

theorem actualH_independent : AlgebraicIndependent ℚ actualHFamily := mixed_independent

theorem actualH_finite : Module.Finite (K actualHFamily) (L 31) :=
  target_finite _ actualH_independent

theorem actualH_degree_positive : 0 < Module.finrank (K actualHFamily) (L 31) := by
  let := actualH_finite
  exact Module.finrank_pos

#print axioms actualH_independent
#print axioms actualH_degree_positive
end
end MF25.BQuarterTwist
