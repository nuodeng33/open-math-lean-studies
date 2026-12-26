import PrefixCoreEval
namespace MF25.PrefixFreedom.Screen
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem eightFiftyFive : excludes 8 55 4 = true := by decide +kernel
theorem eightFiftySix : excludes 8 56 4 = true := by decide +kernel
theorem nineSeventyTwo : excludes 9 72 5 = true := by decide +kernel

end MF25.PrefixFreedom.Screen
