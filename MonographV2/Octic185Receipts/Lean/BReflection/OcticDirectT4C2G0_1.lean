import BReflection.OcticDirectT4C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C2E0_check:
    checkProductListModZero (2^64) 10007 5 10 16 175606407
      (outerProductsAt 0 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E0_check
theorem qDT4C2E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 180318695
      (outerProductsAt 1 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E1_check
end
end MultiplicationBudget.BReflection.OcticRank
