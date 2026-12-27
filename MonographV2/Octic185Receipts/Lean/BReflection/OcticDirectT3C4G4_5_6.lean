import BReflection.OcticDirectT3C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT3C4E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 37428309
      (outerProductsAt 4 qDT3Pairs4)=true:=by decide +kernel
#print axioms qDT3C4E4_check
theorem qDT3C4E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 18932484
      (outerProductsAt 5 qDT3Pairs4)=true:=by decide +kernel
#print axioms qDT3C4E5_check
theorem qDT3C4E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 9033389
      (outerProductsAt 6 qDT3Pairs4)=true:=by decide +kernel
#print axioms qDT3C4E6_check
end
end MultiplicationBudget.BReflection.OcticRank
