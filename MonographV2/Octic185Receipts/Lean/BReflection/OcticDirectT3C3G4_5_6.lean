import BReflection.OcticDirectT3C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C3E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 67857901
      (outerProductsAt 4 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E4_check
theorem qDT3C3E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 35312884
      (outerProductsAt 5 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E5_check
theorem qDT3C3E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 17314785
      (outerProductsAt 6 qDT3Pairs3)=true:=by decide +kernel
#print axioms qDT3C3E6_check
end
end MultiplicationBudget.BReflection.OcticRank
