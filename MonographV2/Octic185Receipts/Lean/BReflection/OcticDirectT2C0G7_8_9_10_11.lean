import BReflection.OcticDirectT2C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C0E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 10047794
      (outerProductsAt 7 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E7_check
theorem qDT2C0E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 4187065
      (outerProductsAt 8 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E8_check
theorem qDT2C0E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1434002
      (outerProductsAt 9 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E9_check
theorem qDT2C0E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 344952
      (outerProductsAt 10 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E10_check
theorem qDT2C0E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 23477
      (outerProductsAt 11 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E11_check
end
end MultiplicationBudget.BReflection.OcticRank
