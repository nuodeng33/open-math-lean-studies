import PrefixPowerSplit
import PrefixPowers.M10L85H3.Part000

namespace MF25.PrefixFreedom.Screen.M10L85H3

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node00015 : powered 10 85 3 5 ⟨[16,8,6,4,2,1,0],65879,9,⟨8,16,6⟩,⟨6,8,3⟩⟩ = true := by decide +kernel

theorem node00016 : powered 10 85 3 5 ⟨[14,8,6,4,2,1,0],16727,10,⟨8,14,6⟩,⟨6,8,3⟩⟩ = true := by decide +kernel

theorem node00017 : powered 10 85 3 6 ⟨[8,6,4,2,1,0],343,6,⟨6,8,3⟩,⟨4,6,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[16,8,6,4,2,1,0],65879,9,⟨8,16,6⟩,⟨6,8,3⟩⟩,
      ⟨[14,8,6,4,2,1,0],16727,10,⟨8,14,6⟩,⟨6,8,3⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00015 (powerCons node00016 powerNil))

theorem node00018 : powered 10 85 3 4 ⟨[28,14,7,6,4,2,1,0],268452055,9,⟨14,28,9⟩,⟨7,14,7⟩⟩ = true := by decide +kernel

theorem node00019 : powered 10 85 3 4 ⟨[21,14,7,6,4,2,1,0],2113751,10,⟨14,21,9⟩,⟨7,14,7⟩⟩ = true := by decide +kernel

theorem node00020 : powered 10 85 3 4 ⟨[20,14,7,6,4,2,1,0],1065175,11,⟨14,20,9⟩,⟨7,14,7⟩⟩ = true := by decide +kernel

theorem node00021 : powered 10 85 3 4 ⟨[18,14,7,6,4,2,1,0],278743,12,⟨14,18,9⟩,⟨7,14,7⟩⟩ = true := by decide +kernel

theorem node00022 : powered 10 85 3 4 ⟨[14,13,7,6,4,2,1,0],24791,12,⟨7,13,9⟩,⟨7,14,7⟩⟩ = true := by decide +kernel

theorem node00023 : powered 10 85 3 4 ⟨[14,12,7,6,4,2,1,0],20695,13,⟨7,12,9⟩,⟨7,14,7⟩⟩ = true := by decide +kernel

theorem node00024 : powered 10 85 3 4 ⟨[14,12,7,6,4,2,1,0],20695,13,⟨6,12,9⟩,⟨7,14,7⟩⟩ = true := by decide +kernel

theorem node00025 : powered 10 85 3 5 ⟨[14,7,6,4,2,1,0],16599,9,⟨7,14,7⟩,⟨6,7,3⟩⟩ = true := by
  exact powerSplit (n:=4)
    [⟨[28,14,7,6,4,2,1,0],268452055,9,⟨14,28,9⟩,⟨7,14,7⟩⟩,
      ⟨[21,14,7,6,4,2,1,0],2113751,10,⟨14,21,9⟩,⟨7,14,7⟩⟩,
      ⟨[20,14,7,6,4,2,1,0],1065175,11,⟨14,20,9⟩,⟨7,14,7⟩⟩,
      ⟨[18,14,7,6,4,2,1,0],278743,12,⟨14,18,9⟩,⟨7,14,7⟩⟩,
      ⟨[14,13,7,6,4,2,1,0],24791,12,⟨7,13,9⟩,⟨7,14,7⟩⟩,
      ⟨[14,12,7,6,4,2,1,0],20695,13,⟨7,12,9⟩,⟨7,14,7⟩⟩,
      ⟨[14,12,7,6,4,2,1,0],20695,13,⟨6,12,9⟩,⟨7,14,7⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00018 (powerCons node00019 (powerCons node00020 (powerCons node00021 (powerCons node00022 (powerCons node00023 (powerCons node00024 powerNil)))))))

theorem node00026 : powered 10 85 3 5 ⟨[13,7,6,4,2,1,0],8407,10,⟨7,13,7⟩,⟨6,7,3⟩⟩ = true := by decide +kernel

theorem node00027 : powered 10 85 3 6 ⟨[7,6,4,2,1,0],215,7,⟨6,7,3⟩,⟨4,6,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[14,7,6,4,2,1,0],16599,9,⟨7,14,7⟩,⟨6,7,3⟩⟩,
      ⟨[13,7,6,4,2,1,0],8407,10,⟨7,13,7⟩,⟨6,7,3⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00025 (powerCons node00026 powerNil))

theorem node00028 : powered 10 85 3 5 ⟨[16,8,6,4,2,1,0],65879,9,⟨8,16,7⟩,⟨4,8,3⟩⟩ = true := by decide +kernel

theorem node00029 : powered 10 85 3 5 ⟨[14,8,6,4,2,1,0],16727,10,⟨8,14,7⟩,⟨4,8,3⟩⟩ = true := by decide +kernel

theorem node00030 : powered 10 85 3 6 ⟨[8,6,4,2,1,0],343,7,⟨4,8,3⟩,⟨4,6,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[16,8,6,4,2,1,0],65879,9,⟨8,16,7⟩,⟨4,8,3⟩⟩,
      ⟨[14,8,6,4,2,1,0],16727,10,⟨8,14,7⟩,⟨4,8,3⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00028 (powerCons node00029 powerNil))

theorem node00031 : powered 10 85 3 6 ⟨[6,5,4,2,1,0],119,8,⟨4,5,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

theorem node00032 : powered 10 85 3 6 ⟨[6,4,3,2,1,0],95,9,⟨4,3,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

theorem node00033 : powered 10 85 3 6 ⟨[6,4,3,2,1,0],95,9,⟨2,3,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

theorem node00034 : powered 10 85 3 7 ⟨[6,4,2,1,0],87,3,⟨4,6,1⟩,⟨2,4,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[12,6,4,2,1,0],4183,3,⟨6,12,3⟩,⟨4,6,1⟩⟩,
      ⟨[10,6,4,2,1,0],1111,5,⟨6,10,3⟩,⟨4,6,1⟩⟩,
      ⟨[8,6,4,2,1,0],343,6,⟨6,8,3⟩,⟨4,6,1⟩⟩,
      ⟨[7,6,4,2,1,0],215,7,⟨6,7,3⟩,⟨4,6,1⟩⟩,
      ⟨[8,6,4,2,1,0],343,7,⟨4,8,3⟩,⟨4,6,1⟩⟩,
      ⟨[6,5,4,2,1,0],119,8,⟨4,5,3⟩,⟨4,6,1⟩⟩,
      ⟨[6,4,3,2,1,0],95,9,⟨4,3,3⟩,⟨4,6,1⟩⟩,
      ⟨[6,4,3,2,1,0],95,9,⟨2,3,3⟩,⟨4,6,1⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00013 (powerCons node00014 (powerCons node00017 (powerCons node00027 (powerCons node00030 (powerCons node00031 (powerCons node00032 (powerCons node00033 powerNil))))))))

theorem node00035 : powered 10 85 3 6 ⟨[10,5,4,2,1,0],1079,5,⟨5,10,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00036 : powered 10 85 3 5 ⟨[18,9,5,4,2,1,0],262711,9,⟨9,18,6⟩,⟨5,9,4⟩⟩ = true := by decide +kernel

theorem node00037 : powered 10 85 3 5 ⟨[14,9,5,4,2,1,0],16951,10,⟨9,14,6⟩,⟨5,9,4⟩⟩ = true := by decide +kernel

theorem node00038 : powered 10 85 3 5 ⟨[13,9,5,4,2,1,0],8759,11,⟨9,13,6⟩,⟨5,9,4⟩⟩ = true := by decide +kernel

theorem node00039 : powered 10 85 3 6 ⟨[9,5,4,2,1,0],567,6,⟨5,9,4⟩,⟨4,5,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[18,9,5,4,2,1,0],262711,9,⟨9,18,6⟩,⟨5,9,4⟩⟩,
      ⟨[14,9,5,4,2,1,0],16951,10,⟨9,14,6⟩,⟨5,9,4⟩⟩,
      ⟨[13,9,5,4,2,1,0],8759,11,⟨9,13,6⟩,⟨5,9,4⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00036 (powerCons node00037 (powerCons node00038 powerNil)))

end MF25.PrefixFreedom.Screen.M10L85H3
