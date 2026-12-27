import BReflection.OcticDirectT4C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C4E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3800147
      (outerProductsAt 7 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E7_check
theorem qDT4C4E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1381043
      (outerProductsAt 8 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E8_check
theorem qDT4C4E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 300261
      (outerProductsAt 9 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E9_check
theorem qDT4C4E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 24965
      (outerProductsAt 10 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E10_check
end
end MultiplicationBudget.BReflection.OcticRank
