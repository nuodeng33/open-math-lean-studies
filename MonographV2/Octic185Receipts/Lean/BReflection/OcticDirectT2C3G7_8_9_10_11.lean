import BReflection.OcticDirectT2C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C3E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 7046001
      (outerProductsAt 7 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E7_check
theorem qDT2C3E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 2664297
      (outerProductsAt 8 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E8_check
theorem qDT2C3E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 938471
      (outerProductsAt 9 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E9_check
theorem qDT2C3E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 222663
      (outerProductsAt 10 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E10_check
theorem qDT2C3E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 18046
      (outerProductsAt 11 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E11_check
end
end MultiplicationBudget.BReflection.OcticRank
