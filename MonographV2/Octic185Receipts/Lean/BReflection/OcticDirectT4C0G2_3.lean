import BReflection.OcticDirectT4C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C0E2_check:
    checkProductListModZero (2^64) 10007 5 10 16 201403551
      (outerProductsAt 2 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E2_check
theorem qDT4C0E3_check:
    checkProductListModZero (2^64) 10007 5 10 16 135095283
      (outerProductsAt 3 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E3_check
end
end MultiplicationBudget.BReflection.OcticRank
