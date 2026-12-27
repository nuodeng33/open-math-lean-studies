import BReflection.OcticDirectT2C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C3E0_check:
    checkProductListModZero (2^64) 10007 5 10 17 199574719
      (outerProductsAt 0 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E0_check
theorem qDT2C3E1_check:
    checkProductListModZero (2^64) 10007 5 10 16 255384659
      (outerProductsAt 1 qDT2Pairs3)=true:=by decide +kernel
#print axioms qDT2C3E1_check
end
end MultiplicationBudget.BReflection.OcticRank
