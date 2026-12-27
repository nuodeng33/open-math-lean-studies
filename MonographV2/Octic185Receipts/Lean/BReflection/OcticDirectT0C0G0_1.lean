import BReflection.OcticDirectT0C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C0E0_check:
    checkProductListModZero (2^64) 10007 5 10 17 276540952
      (outerProductsAt 0 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E0_check
theorem qDT0C0E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 320687945
      (outerProductsAt 1 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E1_check
end
end MultiplicationBudget.BReflection.OcticRank
