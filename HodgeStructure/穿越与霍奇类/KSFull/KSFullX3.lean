import KSFullX2
namespace KSFull
set_option maxRecDepth 14000
set_option maxHeartbeats 20000000

theorem blockX3 : ∀ j k l : R, pureMoment XRows 3 j k l = 1408 * W4 3 j k l := by
  intro j
  fin_cases j <;> decide +kernel
end KSFull
