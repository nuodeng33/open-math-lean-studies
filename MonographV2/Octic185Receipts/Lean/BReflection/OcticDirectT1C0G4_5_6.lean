import BReflection.OcticDirectT1C0Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT1C0E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 78119576
      (outerProductsAt 4 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E4_check
theorem qDT1C0E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 41759532
      (outerProductsAt 5 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E5_check
theorem qDT1C0E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 21139910
      (outerProductsAt 6 qDT1Pairs0)=true:=by decide +kernel
#print axioms qDT1C0E6_check
end
end MultiplicationBudget.BReflection.OcticRank
