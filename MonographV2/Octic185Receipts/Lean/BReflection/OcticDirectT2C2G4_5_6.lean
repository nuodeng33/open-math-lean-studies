import BReflection.OcticDirectT2C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C2E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 33779050
      (outerProductsAt 4 qDT2Pairs2)=true:=by decide +kernel
#print axioms qDT2C2E4_check
theorem qDT2C2E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 18280025
      (outerProductsAt 5 qDT2Pairs2)=true:=by decide +kernel
#print axioms qDT2C2E5_check
theorem qDT2C2E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 8732312
      (outerProductsAt 6 qDT2Pairs2)=true:=by decide +kernel
#print axioms qDT2C2E6_check
end
end MultiplicationBudget.BReflection.OcticRank
