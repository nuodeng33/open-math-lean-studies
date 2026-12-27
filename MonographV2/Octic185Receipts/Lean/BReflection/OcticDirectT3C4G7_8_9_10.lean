import BReflection.OcticDirectT3C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C4E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3738726
      (outerProductsAt 7 qDT3Pairs4)=true:=by decide +kernel
#print axioms qDT3C4E7_check
theorem qDT3C4E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1325400
      (outerProductsAt 8 qDT3Pairs4)=true:=by decide +kernel
#print axioms qDT3C4E8_check
theorem qDT3C4E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 305892
      (outerProductsAt 9 qDT3Pairs4)=true:=by decide +kernel
#print axioms qDT3C4E9_check
theorem qDT3C4E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 27759
      (outerProductsAt 10 qDT3Pairs4)=true:=by decide +kernel
#print axioms qDT3C4E10_check
end
end MultiplicationBudget.BReflection.OcticRank
