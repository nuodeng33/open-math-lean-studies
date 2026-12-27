import BReflection.OcticDirectT2C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C1E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 4591261
      (outerProductsAt 7 qDT2Pairs1)=true:=by decide +kernel
#print axioms qDT2C1E7_check
theorem qDT2C1E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1736376
      (outerProductsAt 8 qDT2Pairs1)=true:=by decide +kernel
#print axioms qDT2C1E8_check
theorem qDT2C1E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 509136
      (outerProductsAt 9 qDT2Pairs1)=true:=by decide +kernel
#print axioms qDT2C1E9_check
theorem qDT2C1E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 58601
      (outerProductsAt 10 qDT2Pairs1)=true:=by decide +kernel
#print axioms qDT2C1E10_check
end
end MultiplicationBudget.BReflection.OcticRank
