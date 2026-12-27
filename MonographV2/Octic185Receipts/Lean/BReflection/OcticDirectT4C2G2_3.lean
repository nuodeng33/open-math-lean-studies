import BReflection.OcticDirectT4C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C2E2_check:
    checkProductListModZero (2^64) 10007 5 10 16 95747982
      (outerProductsAt 2 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E2_check
theorem qDT4C2E3_check:
    checkProductListModZero (2^64) 10007 5 10 16 60289264
      (outerProductsAt 3 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E3_check
end
end MultiplicationBudget.BReflection.OcticRank
