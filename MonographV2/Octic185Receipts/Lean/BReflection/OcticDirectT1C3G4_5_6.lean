import BReflection.OcticDirectT1C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C3E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 66810941
      (outerProductsAt 4 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E4_check
theorem qDT1C3E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 35750488
      (outerProductsAt 5 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E5_check
theorem qDT1C3E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 18014122
      (outerProductsAt 6 qDT1Pairs3)=true:=by decide +kernel
#print axioms qDT1C3E6_check
end
end MultiplicationBudget.BReflection.OcticRank
