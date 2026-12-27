import BReflection.OcticDirectT2C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C3E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 65923944
      (outerProductsAt 4 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E4_check
theorem qDT2C3E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 34275497
      (outerProductsAt 5 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E5_check
theorem qDT2C3E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 16283483
      (outerProductsAt 6 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E6_check
end
end MultiplicationBudget.BReflection.OcticRank
