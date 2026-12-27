import BReflection.OcticDirectT1C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C0E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 10058281
      (outerProductsAt 7 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E7_check
theorem qDT1C0E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 4084596
      (outerProductsAt 8 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E8_check
theorem qDT1C0E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1239365
      (outerProductsAt 9 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E9_check
theorem qDT1C0E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 217725
      (outerProductsAt 10 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E10_check
theorem qDT1C0E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 10376
      (outerProductsAt 11 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E11_check
end
end MultiplicationBudget.BReflection.OcticRank
