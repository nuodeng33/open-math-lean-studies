import BReflection.OcticDirectT0C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C4E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3488917
      (outerProductsAt 7 qDT0Pairs4)=true:=by decide +kernel
#print axioms qDT0C4E7_check
theorem qDT0C4E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1150870
      (outerProductsAt 8 qDT0Pairs4)=true:=by decide +kernel
#print axioms qDT0C4E8_check
theorem qDT0C4E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 298737
      (outerProductsAt 9 qDT0Pairs4)=true:=by decide +kernel
#print axioms qDT0C4E9_check
theorem qDT0C4E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 21839
      (outerProductsAt 10 qDT0Pairs4)=true:=by decide +kernel
#print axioms qDT0C4E10_check
end
end MultiplicationBudget.BReflection.OcticRank
