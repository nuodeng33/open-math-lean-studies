import BReflection.OcticDirectT4C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C4E2_check:
    checkProductListModZero (2^64) 10007 5 10 16 108574366
      (outerProductsAt 2 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E2_check
theorem qDT4C4E3_check:
    checkProductListModZero (2^64) 10007 5 10 16 68939399
      (outerProductsAt 3 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E3_check
end
end MultiplicationBudget.BReflection.OcticRank
