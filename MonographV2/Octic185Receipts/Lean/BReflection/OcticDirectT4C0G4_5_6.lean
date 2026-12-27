import BReflection.OcticDirectT4C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C0E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 78494770
      (outerProductsAt 4 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E4_check
theorem qDT4C0E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 43282307
      (outerProductsAt 5 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E5_check
theorem qDT4C0E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 22233290
      (outerProductsAt 6 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E6_check
end
end MultiplicationBudget.BReflection.OcticRank
