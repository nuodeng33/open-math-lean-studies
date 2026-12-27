import BReflection.OcticDirectT1C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C1E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 39205792
      (outerProductsAt 4 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E4_check
theorem qDT1C1E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 20845619
      (outerProductsAt 5 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E5_check
theorem qDT1C1E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 10314862
      (outerProductsAt 6 qDT1Pairs1)=true:=by decide +kernel
#print axioms qDT1C1E6_check
end
end MultiplicationBudget.BReflection.OcticRank
