import BReflection.OcticDirectT1C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C4E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3737926
      (outerProductsAt 7 qDT1Pairs4)=true:=by decide +kernel
#print axioms qDT1C4E7_check
theorem qDT1C4E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1250670
      (outerProductsAt 8 qDT1Pairs4)=true:=by decide +kernel
#print axioms qDT1C4E8_check
theorem qDT1C4E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 269267
      (outerProductsAt 9 qDT1Pairs4)=true:=by decide +kernel
#print axioms qDT1C4E9_check
theorem qDT1C4E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 29693
      (outerProductsAt 10 qDT1Pairs4)=true:=by decide +kernel
#print axioms qDT1C4E10_check
end
end MultiplicationBudget.BReflection.OcticRank
