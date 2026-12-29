import NineMinor

namespace NineTable

set_option maxRecDepth 4096
set_option maxHeartbeats 6800000

theorem row0 : ∀ j, certified 0 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem row1 : ∀ j, certified 1 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem row2 : ∀ j, certified 2 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem row3 : ∀ j, certified 3 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem row4 : ∀ j, certified 4 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem row5 : ∀ j, certified 5 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem row6 : ∀ j, certified 6 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem row7 : ∀ j, certified 7 j = true := by
  intro j
  fin_cases j <;> decide +kernel

theorem allGood (i j : V) : certified i j = true := by
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j

end NineTable
