module
public import PrefixPower

@[expose] public section
namespace MF25.PrefixFreedom.Screen
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem upperEight : excludesTight 8 57 12 = true := by decide +kernel
theorem upperNine : excludesTight 9 73 12 = true := by decide +kernel
theorem elevenOneHundredEight : excludesTight 11 108 5 = true := by decide +kernel

end MF25.PrefixFreedom.Screen
