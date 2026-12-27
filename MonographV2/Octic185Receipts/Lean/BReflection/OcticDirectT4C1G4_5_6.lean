import BReflection.OcticDirectT4C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C1E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 38028848
      (outerProductsAt 4 qDT4Pairs1)=true:=by decide +kernel
#print axioms qDT4C1E4_check
theorem qDT4C1E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 20751800
      (outerProductsAt 5 qDT4Pairs1)=true:=by decide +kernel
#print axioms qDT4C1E5_check
theorem qDT4C1E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 10280273
      (outerProductsAt 6 qDT4Pairs1)=true:=by decide +kernel
#print axioms qDT4C1E6_check
end
end MultiplicationBudget.BReflection.OcticRank
