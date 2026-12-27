import BReflection.OcticDirectT4C2Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT4C2E7_check:
    checkProductListModZero (2^64) 10007 5 10 15 3825793
      (outerProductsAt 7 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E7_check
theorem qDT4C2E8_check:
    checkProductListModZero (2^64) 10007 5 10 15 1343913
      (outerProductsAt 8 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E8_check
theorem qDT4C2E9_check:
    checkProductListModZero (2^64) 10007 5 10 14 363524
      (outerProductsAt 9 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E9_check
theorem qDT4C2E10_check:
    checkProductListModZero (2^64) 10007 5 10 10 47978
      (outerProductsAt 10 qDT4Pairs2)=true:=by decide +kernel
#print axioms qDT4C2E10_check
end
end MultiplicationBudget.BReflection.OcticRank
