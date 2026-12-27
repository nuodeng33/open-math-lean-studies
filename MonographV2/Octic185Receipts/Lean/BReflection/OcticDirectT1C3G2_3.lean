import BReflection.OcticDirectT1C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C3E2_check:
    checkProductListModZero (2^64) 10007 5 10 16 172252456
      (outerProductsAt 2 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E2_check
theorem qDT1C3E3_check:
    checkProductListModZero (2^64) 10007 5 10 16 113553413
      (outerProductsAt 3 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E3_check
end
end MultiplicationBudget.BReflection.OcticRank
