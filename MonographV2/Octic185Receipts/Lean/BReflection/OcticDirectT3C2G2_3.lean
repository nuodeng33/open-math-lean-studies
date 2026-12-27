import BReflection.OcticDirectT3C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C2E2_check:
    checkProductListModZero (2^64) 10007 5 10 16 98320631
      (outerProductsAt 2 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E2_check
theorem qDT3C2E3_check:
    checkProductListModZero (2^64) 10007 5 10 16 62479682
      (outerProductsAt 3 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E3_check
end
end MultiplicationBudget.BReflection.OcticRank
