import KSFullM0
namespace KSFull
set_option maxRecDepth 14000
set_option maxHeartbeats 20000000

theorem blockM1 : ∀ j k l : R, quad (1,j) (k,l) = cross (1,j) (k,l) := by
  intro j
  fin_cases j <;> decide +kernel
end KSFull
