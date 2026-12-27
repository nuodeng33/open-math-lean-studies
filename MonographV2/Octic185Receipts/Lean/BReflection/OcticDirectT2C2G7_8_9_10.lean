import BReflection.OcticDirectT2C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C2E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3651080
      (outerProductsAt 7 qDT2Pairs2)=true:=by decide +kernel
#print axioms qDT2C2E7_check
theorem qDT2C2E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1322685
      (outerProductsAt 8 qDT2Pairs2)=true:=by decide +kernel
#print axioms qDT2C2E8_check
theorem qDT2C2E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 390198
      (outerProductsAt 9 qDT2Pairs2)=true:=by decide +kernel
#print axioms qDT2C2E9_check
theorem qDT2C2E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 37644
      (outerProductsAt 10 qDT2Pairs2)=true:=by decide +kernel
#print axioms qDT2C2E10_check
end
end MultiplicationBudget.BReflection.OcticRank
