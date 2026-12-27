import BReflection.OcticDirectT3C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C2E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 34722563
      (outerProductsAt 4 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E4_check
theorem qDT3C2E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 18235881
      (outerProductsAt 5 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E5_check
theorem qDT3C2E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 8558850
      (outerProductsAt 6 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E6_check
end
end MultiplicationBudget.BReflection.OcticRank
