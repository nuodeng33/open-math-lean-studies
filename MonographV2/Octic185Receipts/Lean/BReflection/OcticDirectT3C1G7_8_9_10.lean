import BReflection.OcticDirectT3C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C1E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 4353139
      (outerProductsAt 7 qDT3Pairs1)=true:=by decide +kernel
#print axioms qDT3C1E7_check
theorem qDT3C1E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1701224
      (outerProductsAt 8 qDT3Pairs1)=true:=by decide +kernel
#print axioms qDT3C1E8_check
theorem qDT3C1E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 468800
      (outerProductsAt 9 qDT3Pairs1)=true:=by decide +kernel
#print axioms qDT3C1E9_check
theorem qDT3C1E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 65468
      (outerProductsAt 10 qDT3Pairs1)=true:=by decide +kernel
#print axioms qDT3C1E10_check
end
end MultiplicationBudget.BReflection.OcticRank
