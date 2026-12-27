module
public import TiedBig.Words
public import TiedBig.Case002
public import TiedBig.Case003
public import TiedBig.Case020
public import TiedBig.Case028
public import TiedBig.Case041

namespace MultiplicationBudget.BReflection.TiedBig

public theorem allUnits : Units :=
  ⟨unit002, unit003, unit020, unit028, unit041⟩

#print axioms allUnits
end MultiplicationBudget.BReflection.TiedBig
