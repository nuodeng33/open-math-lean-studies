import BReflection.OcticDirectT2C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C1E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 39775543
      (outerProductsAt 4 qDT2Pairs1)=true:=by decide +kernel
#print axioms qDT2C1E4_check
theorem qDT2C1E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 20818951
      (outerProductsAt 5 qDT2Pairs1)=true:=by decide +kernel
#print axioms qDT2C1E5_check
theorem qDT2C1E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 10104359
      (outerProductsAt 6 qDT2Pairs1)=true:=by decide +kernel
#print axioms qDT2C1E6_check
end
end MultiplicationBudget.BReflection.OcticRank
