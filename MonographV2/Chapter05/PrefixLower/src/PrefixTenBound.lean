import PrefixEightBound
import PrefixPowers.M10L89H12.Part006

open MultiplicationBudget.AlgebraicBoundary
namespace MF25.PrefixFreedom
open Screen
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem sevenAbove : excludes 7 45 12 = true := by decide +kernel

theorem D_seven_le44 : D 7 ≤ 44 := by
  have h : D 7 < 45 :=
    Exclusion.upper_D ⟨by decide,by decide,by decide,by decide,basic_test sevenAbove⟩
  exact Nat.le_of_lt_succ h

theorem D_ten_le88 : D 10 ≤ 88 := by
  have h : D 10 < 89 :=
    Exclusion.upper_D ⟨by decide,by decide,by decide,by decide,tight_test M10L89H12.checked⟩
  exact Nat.le_of_lt_succ h

#print axioms D_seven_le44
#print axioms D_ten_le88
end
end MF25.PrefixFreedom
