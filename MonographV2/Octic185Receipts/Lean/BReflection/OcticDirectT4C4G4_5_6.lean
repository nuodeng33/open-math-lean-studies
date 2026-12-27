import BReflection.OcticDirectT4C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C4E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 37778531
      (outerProductsAt 4 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E4_check
theorem qDT4C4E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 19361455
      (outerProductsAt 5 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E5_check
theorem qDT4C4E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 9022212
      (outerProductsAt 6 qDT4Pairs4)=true:=by decide +kernel
#print axioms qDT4C4E6_check
end
end MultiplicationBudget.BReflection.OcticRank
