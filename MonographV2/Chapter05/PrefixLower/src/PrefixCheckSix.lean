import PrefixCoreEval
namespace MF25.PrefixFreedom.Screen

set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem sixThirty : excludes 6 30 5 = true := by decide +kernel
theorem sixThirtyTwo : excludes 6 32 8 = true := by decide +kernel
theorem sevenFortyTwo : excludes 7 42 4 = true := by decide +kernel
theorem sevenFortyFour : excludes 7 44 8 = true := by decide +kernel

end MF25.PrefixFreedom.Screen
