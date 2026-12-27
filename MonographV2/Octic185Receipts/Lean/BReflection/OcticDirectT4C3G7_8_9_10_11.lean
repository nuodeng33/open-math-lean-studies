import BReflection.OcticDirectT4C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C3E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 7713115
      (outerProductsAt 7 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E7_check
theorem qDT4C3E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 3054987
      (outerProductsAt 8 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E8_check
theorem qDT4C3E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1015207
      (outerProductsAt 9 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E9_check
theorem qDT4C3E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 246144
      (outerProductsAt 10 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E10_check
theorem qDT4C3E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 21587
      (outerProductsAt 11 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E11_check
end
end MultiplicationBudget.BReflection.OcticRank
