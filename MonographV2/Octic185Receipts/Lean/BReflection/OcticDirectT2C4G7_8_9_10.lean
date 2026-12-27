import BReflection.OcticDirectT2C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C4E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3637692
      (outerProductsAt 7 qDT2Pairs4)=true:=by decide +kernel
#print axioms qDT2C4E7_check
theorem qDT2C4E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1288843
      (outerProductsAt 8 qDT2Pairs4)=true:=by decide +kernel
#print axioms qDT2C4E8_check
theorem qDT2C4E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 339944
      (outerProductsAt 9 qDT2Pairs4)=true:=by decide +kernel
#print axioms qDT2C4E9_check
theorem qDT2C4E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 22198
      (outerProductsAt 10 qDT2Pairs4)=true:=by decide +kernel
#print axioms qDT2C4E10_check
end
end MultiplicationBudget.BReflection.OcticRank
