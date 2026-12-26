import PrefixPowerSplit
import PrefixPowers.M10L85H3.Part000
import PrefixPowers.M10L85H3.Part001

namespace MF25.PrefixFreedom.Screen.M10L85H3

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node00040 : powered 10 85 3 6 ⟨[7,5,4,2,1,0],183,8,⟨5,7,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00041 : powered 10 85 3 6 ⟨[6,5,4,2,1,0],119,9,⟨5,6,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00042 : powered 10 85 3 5 ⟨[16,8,5,4,2,1,0],65847,9,⟨8,16,8⟩,⟨4,8,4⟩⟩ = true := by decide +kernel

theorem node00043 : powered 10 85 3 5 ⟨[13,8,5,4,2,1,0],8503,10,⟨8,13,8⟩,⟨4,8,4⟩⟩ = true := by decide +kernel

theorem node00044 : powered 10 85 3 6 ⟨[8,5,4,2,1,0],311,8,⟨4,8,4⟩,⟨4,5,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[16,8,5,4,2,1,0],65847,9,⟨8,16,8⟩,⟨4,8,4⟩⟩,
      ⟨[13,8,5,4,2,1,0],8503,10,⟨8,13,8⟩,⟨4,8,4⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00042 (powerCons node00043 powerNil))

theorem node00045 : powered 10 85 3 6 ⟨[6,5,4,2,1,0],119,9,⟨4,6,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00046 : powered 10 85 3 6 ⟨[5,4,3,2,1,0],63,10,⟨4,3,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00047 : powered 10 85 3 6 ⟨[5,4,3,2,1,0],63,10,⟨2,3,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00048 : powered 10 85 3 7 ⟨[5,4,2,1,0],55,4,⟨4,5,1⟩,⟨2,4,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[10,5,4,2,1,0],1079,5,⟨5,10,4⟩,⟨4,5,1⟩⟩,
      ⟨[9,5,4,2,1,0],567,6,⟨5,9,4⟩,⟨4,5,1⟩⟩,
      ⟨[7,5,4,2,1,0],183,8,⟨5,7,4⟩,⟨4,5,1⟩⟩,
      ⟨[6,5,4,2,1,0],119,9,⟨5,6,4⟩,⟨4,5,1⟩⟩,
      ⟨[8,5,4,2,1,0],311,8,⟨4,8,4⟩,⟨4,5,1⟩⟩,
      ⟨[6,5,4,2,1,0],119,9,⟨4,6,4⟩,⟨4,5,1⟩⟩,
      ⟨[5,4,3,2,1,0],63,10,⟨4,3,4⟩,⟨4,5,1⟩⟩,
      ⟨[5,4,3,2,1,0],63,10,⟨2,3,4⟩,⟨4,5,1⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00035 (powerCons node00039 (powerCons node00040 (powerCons node00041 (powerCons node00044 (powerCons node00045 (powerCons node00046 (powerCons node00047 powerNil))))))))

theorem node00049 : powered 10 85 3 6 ⟨[8,4,3,2,1,0],287,8,⟨4,8,5⟩,⟨2,3,1⟩⟩ = true := by decide +kernel

theorem node00050 : powered 10 85 3 6 ⟨[7,4,3,2,1,0],159,9,⟨4,7,5⟩,⟨2,3,1⟩⟩ = true := by decide +kernel

theorem node00051 : powered 10 85 3 6 ⟨[6,4,3,2,1,0],95,10,⟨4,6,5⟩,⟨2,3,1⟩⟩ = true := by decide +kernel

theorem node00052 : powered 10 85 3 6 ⟨[5,4,3,2,1,0],63,11,⟨4,5,5⟩,⟨2,3,1⟩⟩ = true := by decide +kernel

theorem node00053 : powered 10 85 3 6 ⟨[6,4,3,2,1,0],95,10,⟨3,6,5⟩,⟨2,3,1⟩⟩ = true := by decide +kernel

theorem node00054 : powered 10 85 3 6 ⟨[5,4,3,2,1,0],63,11,⟨3,5,5⟩,⟨2,3,1⟩⟩ = true := by decide +kernel

theorem node00055 : powered 10 85 3 7 ⟨[4,3,2,1,0],31,5,⟨2,3,1⟩,⟨2,4,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[8,4,3,2,1,0],287,8,⟨4,8,5⟩,⟨2,3,1⟩⟩,
      ⟨[7,4,3,2,1,0],159,9,⟨4,7,5⟩,⟨2,3,1⟩⟩,
      ⟨[6,4,3,2,1,0],95,10,⟨4,6,5⟩,⟨2,3,1⟩⟩,
      ⟨[5,4,3,2,1,0],63,11,⟨4,5,5⟩,⟨2,3,1⟩⟩,
      ⟨[6,4,3,2,1,0],95,10,⟨3,6,5⟩,⟨2,3,1⟩⟩,
      ⟨[5,4,3,2,1,0],63,11,⟨3,5,5⟩,⟨2,3,1⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00049 (powerCons node00050 (powerCons node00051 (powerCons node00052 (powerCons node00053 (powerCons node00054 powerNil))))))

theorem node00056 : powered 10 85 3 8 ⟨[4,2,1,0],23,1,⟨2,4,0⟩,⟨1,2,0⟩⟩ = true := by
  exact powerSplit (n:=7)
    [⟨[8,4,2,1,0],279,2,⟨4,8,1⟩,⟨2,4,0⟩⟩,
      ⟨[6,4,2,1,0],87,3,⟨4,6,1⟩,⟨2,4,0⟩⟩,
      ⟨[5,4,2,1,0],55,4,⟨4,5,1⟩,⟨2,4,0⟩⟩,
      ⟨[4,3,2,1,0],31,5,⟨2,3,1⟩,⟨2,4,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00012 (powerCons node00034 (powerCons node00048 (powerCons node00055 powerNil))))

theorem node00057 : powered 10 85 3 6 ⟨[12,6,3,2,1,0],4175,4,⟨6,12,4⟩,⟨3,6,2⟩⟩ = true := by decide +kernel

theorem node00058 : powered 10 85 3 6 ⟨[9,6,3,2,1,0],591,6,⟨6,9,4⟩,⟨3,6,2⟩⟩ = true := by decide +kernel

theorem node00059 : powered 10 85 3 5 ⟨[16,8,6,3,2,1,0],65871,9,⟨8,16,7⟩,⟨6,8,4⟩⟩ = true := by decide +kernel

theorem node00060 : powered 10 85 3 5 ⟨[14,8,6,3,2,1,0],16719,10,⟨8,14,7⟩,⟨6,8,4⟩⟩ = true := by decide +kernel

theorem node00061 : powered 10 85 3 6 ⟨[8,6,3,2,1,0],335,7,⟨6,8,4⟩,⟨3,6,2⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[16,8,6,3,2,1,0],65871,9,⟨8,16,7⟩,⟨6,8,4⟩⟩,
      ⟨[14,8,6,3,2,1,0],16719,10,⟨8,14,7⟩,⟨6,8,4⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00059 (powerCons node00060 powerNil))

theorem node00062 : powered 10 85 3 4 ⟨[28,14,7,6,3,2,1,0],268452047,9,⟨14,28,9⟩,⟨7,14,8⟩⟩ = true := by decide +kernel

end MF25.PrefixFreedom.Screen.M10L85H3
