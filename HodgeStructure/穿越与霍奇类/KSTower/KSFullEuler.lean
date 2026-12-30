import KSFullMultiplicity
namespace KSGrid
open NineTable
set_option maxRecDepth 4000
set_option maxHeartbeats 9500000

theorem euler0 : ∀ j, test 0 j = true := by decide +kernel
theorem euler1 : ∀ j, test 1 j = true := by decide +kernel
theorem euler2 : ∀ j, test 2 j = true := by decide +kernel
theorem euler3 : ∀ j, test 3 j = true := by decide +kernel
theorem euler4 : ∀ j, test 4 j = true := by decide +kernel
theorem euler5 : ∀ j, test 5 j = true := by decide +kernel
theorem euler6 : ∀ j, test 6 j = true := by decide +kernel
theorem euler7 : ∀ j, test 7 j = true := by decide +kernel

theorem checkedEuler (i j : V) : test i j = true := by
  fin_cases i
  · exact euler0 j
  · exact euler1 j
  · exact euler2 j
  · exact euler3 j
  · exact euler4 j
  · exact euler5 j
  · exact euler6 j
  · exact euler7 j

end KSGrid
