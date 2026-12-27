import BReflection.OcticDirectT0C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C2E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3569242
      (outerProductsAt 7 qDT0Pairs2)=true:=by decide +kernel
#print axioms qDT0C2E7_check
theorem qDT0C2E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1223732
      (outerProductsAt 8 qDT0Pairs2)=true:=by decide +kernel
#print axioms qDT0C2E8_check
theorem qDT0C2E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 371777
      (outerProductsAt 9 qDT0Pairs2)=true:=by decide +kernel
#print axioms qDT0C2E9_check
theorem qDT0C2E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 52327
      (outerProductsAt 10 qDT0Pairs2)=true:=by decide +kernel
#print axioms qDT0C2E10_check
end
end MultiplicationBudget.BReflection.OcticRank
