import BReflection.OcticDirectT0C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C2E0_check:
    checkProductListModZero (2^64) 10007 5 10 16 178820913
      (outerProductsAt 0 qDT0Pairs2)=true:=by decide +kernel
#print axioms qDT0C2E0_check
theorem qDT0C2E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 178036751
      (outerProductsAt 1 qDT0Pairs2)=true:=by decide +kernel
#print axioms qDT0C2E1_check
end
end MultiplicationBudget.BReflection.OcticRank
