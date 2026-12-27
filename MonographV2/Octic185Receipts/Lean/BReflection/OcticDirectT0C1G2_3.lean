import BReflection.OcticDirectT0C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C1E2_check:
    checkProductListModZero (2^64) 10007 5 10 16 114188545
      (outerProductsAt 2 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E2_check
theorem qDT0C1E3_check:
    checkProductListModZero (2^64) 10007 5 10 16 73522913
      (outerProductsAt 3 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E3_check
end
end MultiplicationBudget.BReflection.OcticRank
