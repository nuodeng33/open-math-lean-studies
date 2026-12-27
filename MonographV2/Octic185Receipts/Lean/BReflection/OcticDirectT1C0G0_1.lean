import BReflection.OcticDirectT1C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C0E0_check:
    checkProductListModZero (2^64) 10007 5 10 17 276074427
      (outerProductsAt 0 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E0_check
theorem qDT1C0E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 321255300
      (outerProductsAt 1 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E1_check
end
end MultiplicationBudget.BReflection.OcticRank
