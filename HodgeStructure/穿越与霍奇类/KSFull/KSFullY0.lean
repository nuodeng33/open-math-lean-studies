import KSFullM3
namespace KSFull
set_option maxRecDepth 14000
set_option maxHeartbeats 20000000

theorem blockY0 : ∀ j k l : R, pureMoment YRows 0 j k l = 352 * W4 0 j k l := by
  intro j
  fin_cases j <;> decide +kernel
end KSFull
