import BReflection.OcticDirectT0C3Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C3E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 67332447
      (outerProductsAt 4 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E4_check
theorem qDT0C3E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 35714380
      (outerProductsAt 5 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E5_check
theorem qDT0C3E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 17633838
      (outerProductsAt 6 qDT0Pairs3)=true:=by decide +kernel
#print axioms qDT0C3E6_check
end
end MultiplicationBudget.BReflection.OcticRank
