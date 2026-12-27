import BReflection.OcticDirectT0C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C1E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 4622132
      (outerProductsAt 7 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E7_check
theorem qDT0C1E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1571054
      (outerProductsAt 8 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E8_check
theorem qDT0C1E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 457324
      (outerProductsAt 9 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E9_check
theorem qDT0C1E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 53578
      (outerProductsAt 10 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E10_check
end
end MultiplicationBudget.BReflection.OcticRank
