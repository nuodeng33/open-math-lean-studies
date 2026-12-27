import BReflection.OcticDirectT4C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C1E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 4769774
      (outerProductsAt 7 qDT4Pairs1)=true:=by decide +kernel
#print axioms qDT4C1E7_check
theorem qDT4C1E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1789446
      (outerProductsAt 8 qDT4Pairs1)=true:=by decide +kernel
#print axioms qDT4C1E8_check
theorem qDT4C1E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 511184
      (outerProductsAt 9 qDT4Pairs1)=true:=by decide +kernel
#print axioms qDT4C1E9_check
theorem qDT4C1E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 63106
      (outerProductsAt 10 qDT4Pairs1)=true:=by decide +kernel
#print axioms qDT4C1E10_check
end
end MultiplicationBudget.BReflection.OcticRank
