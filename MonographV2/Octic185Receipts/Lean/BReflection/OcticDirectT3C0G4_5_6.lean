import BReflection.OcticDirectT3C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C0E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 79431005
      (outerProductsAt 4 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E4_check
theorem qDT3C0E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 42460281
      (outerProductsAt 5 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E5_check
theorem qDT3C0E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 22289950
      (outerProductsAt 6 qDT3Pairs0)=true:=by decide +kernel
#print axioms qDT3C0E6_check
end
end MultiplicationBudget.BReflection.OcticRank
