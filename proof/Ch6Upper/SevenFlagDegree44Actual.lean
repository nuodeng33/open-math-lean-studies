module
public import Ch6Upper.SevenFlagDegree44Lower
public import Ch6Upper.SevenFlagObstruction

@[expose] public section
namespace MF25.SevenFlag
open MultiplicationBudget MultiplicationBudget.AlgebraicBoundary
theorem D_seven_eq44_actual : D 7=44 := D_seven_eq44_of_noIdentity noIdentity_seven44_actual
#print axioms D_seven_eq44_actual
end MF25.SevenFlag
