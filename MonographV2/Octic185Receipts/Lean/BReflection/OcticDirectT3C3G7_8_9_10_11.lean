import BReflection.OcticDirectT3C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C3E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 7979252
      (outerProductsAt 7 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E7_check
theorem qDT3C3E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 3109572
      (outerProductsAt 8 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E8_check
theorem qDT3C3E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1024242
      (outerProductsAt 9 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E9_check
theorem qDT3C3E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 227202
      (outerProductsAt 10 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E10_check
theorem qDT3C3E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 20175
      (outerProductsAt 11 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E11_check
end
end MultiplicationBudget.BReflection.OcticRank
