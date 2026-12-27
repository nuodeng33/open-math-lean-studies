import BReflection.OcticDirectT4C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C3E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 66304549
      (outerProductsAt 4 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E4_check
theorem qDT4C3E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 34826497
      (outerProductsAt 5 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E5_check
theorem qDT4C3E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 17092118
      (outerProductsAt 6 qDT4Pairs3)=true:=by decide +kernel
#print axioms qDT4C3E6_check
end
end MultiplicationBudget.BReflection.OcticRank
