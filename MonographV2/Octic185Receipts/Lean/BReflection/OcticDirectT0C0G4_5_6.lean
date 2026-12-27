import BReflection.OcticDirectT0C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C0E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 77135849
      (outerProductsAt 4 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E4_check
theorem qDT0C0E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 41906700
      (outerProductsAt 5 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E5_check
theorem qDT0C0E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 21378605
      (outerProductsAt 6 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E6_check
end
end MultiplicationBudget.BReflection.OcticRank
