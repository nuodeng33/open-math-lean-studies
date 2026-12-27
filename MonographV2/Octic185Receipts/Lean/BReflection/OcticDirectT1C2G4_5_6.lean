import BReflection.OcticDirectT1C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C2E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 34759026
      (outerProductsAt 4 qDT1Pairs2)=true:=by decide +kernel
#print axioms qDT1C2E4_check
theorem qDT1C2E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 17954584
      (outerProductsAt 5 qDT1Pairs2)=true:=by decide +kernel
#print axioms qDT1C2E5_check
theorem qDT1C2E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 8767656
      (outerProductsAt 6 qDT1Pairs2)=true:=by decide +kernel
#print axioms qDT1C2E6_check
end
end MultiplicationBudget.BReflection.OcticRank
