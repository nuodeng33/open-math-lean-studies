import BReflection.OcticDirectT0C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT0C0E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 10102202
      (outerProductsAt 7 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E7_check
theorem qDT0C0E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 3968109
      (outerProductsAt 8 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E8_check
theorem qDT0C0E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1326702
      (outerProductsAt 9 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E9_check
theorem qDT0C0E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 253478
      (outerProductsAt 10 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E10_check
theorem qDT0C0E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 13541
      (outerProductsAt 11 qDT0Pairs0)=true:=by decide +kernel
#print axioms qDT0C0E11_check
end
end MultiplicationBudget.BReflection.OcticRank
