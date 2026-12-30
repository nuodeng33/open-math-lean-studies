import KSFullGauss
namespace KSFull
set_option maxRecDepth 14000
set_option maxHeartbeats 18000000

theorem block0 : ∀ j k l : R, quad (0,j) (k,l) = cross (0,j) (k,l) := by
  intro j
  fin_cases j <;> decide +kernel
end KSFull
