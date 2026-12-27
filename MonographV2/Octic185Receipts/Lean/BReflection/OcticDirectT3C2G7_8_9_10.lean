import BReflection.OcticDirectT3C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C2E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3646677
      (outerProductsAt 7 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E7_check
theorem qDT3C2E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1397776
      (outerProductsAt 8 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E8_check
theorem qDT3C2E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 327974
      (outerProductsAt 9 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E9_check
theorem qDT3C2E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 59224
      (outerProductsAt 10 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E10_check
end
end MultiplicationBudget.BReflection.OcticRank
