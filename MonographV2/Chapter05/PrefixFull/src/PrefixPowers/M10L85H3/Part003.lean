import PrefixPowerSplit
import PrefixPowers.M10L85H3.Part002

namespace MF25.PrefixFreedom.Screen.M10L85H3

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node00063 : powered 10 85 3 4 ⟨[21,14,7,6,3,2,1,0],2113743,10,⟨14,21,9⟩,⟨7,14,8⟩⟩ = true := by decide +kernel

theorem node00064 : powered 10 85 3 4 ⟨[20,14,7,6,3,2,1,0],1065167,11,⟨14,20,9⟩,⟨7,14,8⟩⟩ = true := by decide +kernel

theorem node00065 : powered 10 85 3 4 ⟨[17,14,7,6,3,2,1,0],147663,12,⟨14,17,9⟩,⟨7,14,8⟩⟩ = true := by decide +kernel

theorem node00066 : powered 10 85 3 4 ⟨[14,13,7,6,3,2,1,0],24783,12,⟨7,13,9⟩,⟨7,14,8⟩⟩ = true := by decide +kernel

theorem node00067 : powered 10 85 3 4 ⟨[14,12,7,6,3,2,1,0],20687,13,⟨7,12,9⟩,⟨7,14,8⟩⟩ = true := by decide +kernel

theorem node00068 : powered 10 85 3 4 ⟨[14,12,7,6,3,2,1,0],20687,13,⟨6,12,9⟩,⟨7,14,8⟩⟩ = true := by decide +kernel

theorem node00069 : powered 10 85 3 5 ⟨[14,7,6,3,2,1,0],16591,9,⟨7,14,8⟩,⟨6,7,4⟩⟩ = true := by
  exact powerSplit (n:=4)
    [⟨[28,14,7,6,3,2,1,0],268452047,9,⟨14,28,9⟩,⟨7,14,8⟩⟩,
      ⟨[21,14,7,6,3,2,1,0],2113743,10,⟨14,21,9⟩,⟨7,14,8⟩⟩,
      ⟨[20,14,7,6,3,2,1,0],1065167,11,⟨14,20,9⟩,⟨7,14,8⟩⟩,
      ⟨[17,14,7,6,3,2,1,0],147663,12,⟨14,17,9⟩,⟨7,14,8⟩⟩,
      ⟨[14,13,7,6,3,2,1,0],24783,12,⟨7,13,9⟩,⟨7,14,8⟩⟩,
      ⟨[14,12,7,6,3,2,1,0],20687,13,⟨7,12,9⟩,⟨7,14,8⟩⟩,
      ⟨[14,12,7,6,3,2,1,0],20687,13,⟨6,12,9⟩,⟨7,14,8⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00062 (powerCons node00063 (powerCons node00064 (powerCons node00065 (powerCons node00066 (powerCons node00067 (powerCons node00068 powerNil)))))))

theorem node00070 : powered 10 85 3 5 ⟨[13,7,6,3,2,1,0],8399,10,⟨7,13,8⟩,⟨6,7,4⟩⟩ = true := by decide +kernel

theorem node00071 : powered 10 85 3 6 ⟨[7,6,3,2,1,0],207,8,⟨6,7,4⟩,⟨3,6,2⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[14,7,6,3,2,1,0],16591,9,⟨7,14,8⟩,⟨6,7,4⟩⟩,
      ⟨[13,7,6,3,2,1,0],8399,10,⟨7,13,8⟩,⟨6,7,4⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00069 (powerCons node00070 powerNil))

theorem node00072 : powered 10 85 3 6 ⟨[6,5,3,2,1,0],111,9,⟨3,5,4⟩,⟨3,6,2⟩⟩ = true := by decide +kernel

theorem node00073 : powered 10 85 3 6 ⟨[6,4,3,2,1,0],95,10,⟨3,4,4⟩,⟨3,6,2⟩⟩ = true := by decide +kernel

theorem node00074 : powered 10 85 3 6 ⟨[6,4,3,2,1,0],95,10,⟨2,4,4⟩,⟨3,6,2⟩⟩ = true := by decide +kernel

theorem node00075 : powered 10 85 3 7 ⟨[6,3,2,1,0],79,4,⟨3,6,2⟩,⟨2,3,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[12,6,3,2,1,0],4175,4,⟨6,12,4⟩,⟨3,6,2⟩⟩,
      ⟨[9,6,3,2,1,0],591,6,⟨6,9,4⟩,⟨3,6,2⟩⟩,
      ⟨[8,6,3,2,1,0],335,7,⟨6,8,4⟩,⟨3,6,2⟩⟩,
      ⟨[7,6,3,2,1,0],207,8,⟨6,7,4⟩,⟨3,6,2⟩⟩,
      ⟨[6,5,3,2,1,0],111,9,⟨3,5,4⟩,⟨3,6,2⟩⟩,
      ⟨[6,4,3,2,1,0],95,10,⟨3,4,4⟩,⟨3,6,2⟩⟩,
      ⟨[6,4,3,2,1,0],95,10,⟨2,4,4⟩,⟨3,6,2⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00057 (powerCons node00058 (powerCons node00061 (powerCons node00071 (powerCons node00072 (powerCons node00073 (powerCons node00074 powerNil)))))))

theorem node00076 : powered 10 85 3 6 ⟨[10,5,3,2,1,0],1071,7,⟨5,10,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00077 : powered 10 85 3 6 ⟨[8,5,3,2,1,0],303,8,⟨5,8,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00078 : powered 10 85 3 6 ⟨[7,5,3,2,1,0],175,9,⟨5,7,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00079 : powered 10 85 3 6 ⟨[6,5,3,2,1,0],111,10,⟨5,6,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00080 : powered 10 85 3 6 ⟨[6,5,3,2,1,0],111,10,⟨3,6,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00081 : powered 10 85 3 6 ⟨[5,4,3,2,1,0],63,11,⟨3,4,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00082 : powered 10 85 3 6 ⟨[5,4,3,2,1,0],63,11,⟨2,4,5⟩,⟨3,5,2⟩⟩ = true := by decide +kernel

theorem node00083 : powered 10 85 3 7 ⟨[5,3,2,1,0],47,5,⟨3,5,2⟩,⟨2,3,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[10,5,3,2,1,0],1071,7,⟨5,10,5⟩,⟨3,5,2⟩⟩,
      ⟨[8,5,3,2,1,0],303,8,⟨5,8,5⟩,⟨3,5,2⟩⟩,
      ⟨[7,5,3,2,1,0],175,9,⟨5,7,5⟩,⟨3,5,2⟩⟩,
      ⟨[6,5,3,2,1,0],111,10,⟨5,6,5⟩,⟨3,5,2⟩⟩,
      ⟨[6,5,3,2,1,0],111,10,⟨3,6,5⟩,⟨3,5,2⟩⟩,
      ⟨[5,4,3,2,1,0],63,11,⟨3,4,5⟩,⟨3,5,2⟩⟩,
      ⟨[5,4,3,2,1,0],63,11,⟨2,4,5⟩,⟨3,5,2⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00076 (powerCons node00077 (powerCons node00078 (powerCons node00079 (powerCons node00080 (powerCons node00081 (powerCons node00082 powerNil)))))))

theorem node00084 : powered 10 85 3 7 ⟨[4,3,2,1,0],31,6,⟨3,4,2⟩,⟨2,3,0⟩⟩ = true := by decide +kernel

theorem node00085 : powered 10 85 3 7 ⟨[4,3,2,1,0],31,6,⟨2,4,2⟩,⟨2,3,0⟩⟩ = true := by decide +kernel

theorem node00086 : powered 10 85 3 8 ⟨[3,2,1,0],15,2,⟨2,3,0⟩,⟨1,2,0⟩⟩ = true := by
  exact powerSplit (n:=7)
    [⟨[6,3,2,1,0],79,4,⟨3,6,2⟩,⟨2,3,0⟩⟩,
      ⟨[5,3,2,1,0],47,5,⟨3,5,2⟩,⟨2,3,0⟩⟩,
      ⟨[4,3,2,1,0],31,6,⟨3,4,2⟩,⟨2,3,0⟩⟩,
      ⟨[4,3,2,1,0],31,6,⟨2,4,2⟩,⟨2,3,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00075 (powerCons node00083 (powerCons node00084 (powerCons node00085 powerNil))))

theorem node00087 : powered 10 85 3 9 ⟨[2,1,0],7,0,⟨1,2,0⟩,⟨0,0,0⟩⟩ = true := by
  exact powerSplit (n:=8)
    [⟨[4,2,1,0],23,1,⟨2,4,0⟩,⟨1,2,0⟩⟩,
      ⟨[3,2,1,0],15,2,⟨2,3,0⟩,⟨1,2,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00056 (powerCons node00086 powerNil))

theorem node00088 : powered 10 85 3 10 ⟨[1,0],3,0,⟨0,0,0⟩,⟨0,0,0⟩⟩ = true := by
  exact powerSplit (n:=9)
    [⟨[2,1,0],7,0,⟨1,2,0⟩,⟨0,0,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00087 powerNil)

theorem checked : excludesTight 10 85 3 = true := node00088

end MF25.PrefixFreedom.Screen.M10L85H3
