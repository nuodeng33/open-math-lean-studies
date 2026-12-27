import BReflection.OcticDirectT1C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C1E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 4654316
      (outerProductsAt 7 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E7_check
theorem qDT1C1E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1786611
      (outerProductsAt 8 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E8_check
theorem qDT1C1E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 413548
      (outerProductsAt 9 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E9_check
theorem qDT1C1E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 44097
      (outerProductsAt 10 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E10_check
end
end MultiplicationBudget.BReflection.OcticRank
