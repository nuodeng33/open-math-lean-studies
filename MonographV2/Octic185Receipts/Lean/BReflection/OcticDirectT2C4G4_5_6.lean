import BReflection.OcticDirectT2C4Pairs
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem qDT2C4E4_check:
    checkProductListModZero (2^64) 10007 5 10 16 35752560
      (outerProductsAt 4 qDT2Pairs4)=true:=by decide +kernel
#print axioms qDT2C4E4_check
theorem qDT2C4E5_check:
    checkProductListModZero (2^64) 10007 5 10 16 18155666
      (outerProductsAt 5 qDT2Pairs4)=true:=by decide +kernel
#print axioms qDT2C4E5_check
theorem qDT2C4E6_check:
    checkProductListModZero (2^64) 10007 5 10 16 8371561
      (outerProductsAt 6 qDT2Pairs4)=true:=by decide +kernel
#print axioms qDT2C4E6_check
end
end MultiplicationBudget.BReflection.OcticRank
