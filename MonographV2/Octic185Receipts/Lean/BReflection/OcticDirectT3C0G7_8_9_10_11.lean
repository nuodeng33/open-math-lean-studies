import BReflection.OcticDirectT3C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C0E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 10527312
      (outerProductsAt 7 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E7_check
theorem qDT3C0E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 4117149
      (outerProductsAt 8 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E8_check
theorem qDT3C0E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1384316
      (outerProductsAt 9 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E9_check
theorem qDT3C0E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 304275
      (outerProductsAt 10 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E10_check
theorem qDT3C0E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 17108
      (outerProductsAt 11 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E11_check
end
end MultiplicationBudget.BReflection.OcticRank
