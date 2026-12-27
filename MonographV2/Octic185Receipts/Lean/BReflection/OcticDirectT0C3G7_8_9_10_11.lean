import BReflection.OcticDirectT0C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C3E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 7979597
      (outerProductsAt 7 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E7_check
theorem qDT0C3E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 3217140
      (outerProductsAt 8 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E8_check
theorem qDT0C3E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1013604
      (outerProductsAt 9 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E9_check
theorem qDT0C3E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 256742
      (outerProductsAt 10 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E10_check
theorem qDT0C3E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 20345
      (outerProductsAt 11 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E11_check
end
end MultiplicationBudget.BReflection.OcticRank
