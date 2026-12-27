import BReflection.OcticDirectT4C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C0E7_check:
    checkProductListModZero (2^64) 10007 5 10 16 10344566
      (outerProductsAt 7 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E7_check
theorem qDT4C0E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 4386544
      (outerProductsAt 8 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E8_check
theorem qDT4C0E9_check:
    checkProductListModZero (2^64) 10007 5 10 15 1370061
      (outerProductsAt 9 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E9_check
theorem qDT4C0E10_check:
    checkProductListModZero (2^64) 10007 5 10 14 236906
      (outerProductsAt 10 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E10_check
theorem qDT4C0E11_check:
    checkProductListModZero (2^64) 10007 5 10 10 17082
      (outerProductsAt 11 qDT4Pairs0)=true:=by decide +kernel
#print axioms qDT4C0E11_check
end
end MultiplicationBudget.BReflection.OcticRank
