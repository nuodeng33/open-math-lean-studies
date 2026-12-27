import BReflection.OcticDirectT1C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C1E0_check:
    checkProductListModZero (2^64) 10007 5 10 16 199623593
      (outerProductsAt 0 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E0_check
theorem qDT1C1E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 205115468
      (outerProductsAt 1 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E1_check
end
end MultiplicationBudget.BReflection.OcticRank
