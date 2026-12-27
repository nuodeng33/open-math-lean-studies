import BReflection.OcticDirectT0C1Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C1E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 40058411
      (outerProductsAt 4 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E4_check
theorem qDT0C1E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 20988321
      (outerProductsAt 5 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E5_check
theorem qDT0C1E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 10115409
      (outerProductsAt 6 qDT0Pairs1)=true:=by decide +kernel
#print axioms qDT0C1E6_check
end
end MultiplicationBudget.BReflection.OcticRank
