import BReflection.OcticDirectT2C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C0E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 77353022
      (outerProductsAt 4 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E4_check
theorem qDT2C0E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 42257531
      (outerProductsAt 5 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E5_check
theorem qDT2C0E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 21212074
      (outerProductsAt 6 qDT2Pairs0)=true:=by decide +kernel
#print axioms qDT2C0E6_check
end
end MultiplicationBudget.BReflection.OcticRank
