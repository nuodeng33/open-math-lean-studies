import BReflection.OcticDirectT3C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C2E0_check:
    checkProductListModZero (2^64) 10007 5 10 16 178586212
      (outerProductsAt 0 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E0_check
theorem qDT3C2E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 181903699
      (outerProductsAt 1 qDT3Pairs2)=true:=by decide +kernel
#print axioms qDT3C2E1_check
end
end MultiplicationBudget.BReflection.OcticRank
