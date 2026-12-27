import BReflection.OcticDirectT0C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C4E0_check:
    checkProductListModZero (2^64) 10007 5 10 16 177071472
      (outerProductsAt 0 qDT0Pairs4)=true:=by decide +kernel
#print axioms qDT0C4E0_check
theorem qDT0C4E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 185019436
      (outerProductsAt 1 qDT0Pairs4)=true:=by decide +kernel
#print axioms qDT0C4E1_check
end
end MultiplicationBudget.BReflection.OcticRank
