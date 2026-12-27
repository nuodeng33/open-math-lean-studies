import BReflection.OcticDirectT1C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C3E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 8120822
      (outerProductsAt 7 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E7_check
theorem qDT1C3E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 3282538
      (outerProductsAt 8 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E8_check
theorem qDT1C3E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 981564
      (outerProductsAt 9 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E9_check
theorem qDT1C3E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 221142
      (outerProductsAt 10 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E10_check
theorem qDT1C3E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 14219
      (outerProductsAt 11 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E11_check
end
end MultiplicationBudget.BReflection.OcticRank
