import KSFullSigned
namespace KSFull
open NineTable

set_option maxRecDepth 4200
set_option maxHeartbeats 13000000

theorem legMat : ∀ i x y, fast i x y = mat (applyAfter (gamma i) complexUnit) x y := by
  intro i
  apply fullEq
  fin_cases i <;> decide +kernel

theorem chiMat : ∀ x y, quick h3 x y = mat chiS x y := by
  apply fullEq
  decide +kernel

end KSFull
