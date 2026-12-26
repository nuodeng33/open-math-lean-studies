import PrefixPowerSplit

namespace MF25.PrefixFreedom.Screen.M10L85H3

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node00000 : powered 10 85 3 6 ⟨[16,8,4,2,1,0],65815,2,⟨8,16,2⟩,⟨4,8,1⟩⟩ = true := by decide +kernel

theorem node00001 : powered 10 85 3 6 ⟨[12,8,4,2,1,0],4375,3,⟨8,12,2⟩,⟨4,8,1⟩⟩ = true := by decide +kernel

theorem node00002 : powered 10 85 3 6 ⟨[10,8,4,2,1,0],1303,4,⟨8,10,2⟩,⟨4,8,1⟩⟩ = true := by decide +kernel

theorem node00003 : powered 10 85 3 6 ⟨[9,8,4,2,1,0],791,5,⟨8,9,2⟩,⟨4,8,1⟩⟩ = true := by decide +kernel

theorem node00004 : powered 10 85 3 5 ⟨[16,8,6,4,2,1,0],65879,9,⟨8,16,6⟩,⟨4,6,2⟩⟩ = true := by decide +kernel

theorem node00005 : powered 10 85 3 5 ⟨[14,8,6,4,2,1,0],16727,10,⟨8,14,6⟩,⟨4,6,2⟩⟩ = true := by decide +kernel

theorem node00006 : powered 10 85 3 6 ⟨[8,6,4,2,1,0],343,6,⟨4,6,2⟩,⟨4,8,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[16,8,6,4,2,1,0],65879,9,⟨8,16,6⟩,⟨4,6,2⟩⟩,
      ⟨[14,8,6,4,2,1,0],16727,10,⟨8,14,6⟩,⟨4,6,2⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00004 (powerCons node00005 powerNil))

theorem node00007 : powered 10 85 3 5 ⟨[16,8,5,4,2,1,0],65847,9,⟨8,16,7⟩,⟨4,5,2⟩⟩ = true := by decide +kernel

theorem node00008 : powered 10 85 3 5 ⟨[13,8,5,4,2,1,0],8503,10,⟨8,13,7⟩,⟨4,5,2⟩⟩ = true := by decide +kernel

theorem node00009 : powered 10 85 3 6 ⟨[8,5,4,2,1,0],311,7,⟨4,5,2⟩,⟨4,8,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[16,8,5,4,2,1,0],65847,9,⟨8,16,7⟩,⟨4,5,2⟩⟩,
      ⟨[13,8,5,4,2,1,0],8503,10,⟨8,13,7⟩,⟨4,5,2⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00007 (powerCons node00008 powerNil))

theorem node00010 : powered 10 85 3 6 ⟨[8,4,3,2,1,0],287,8,⟨4,3,2⟩,⟨4,8,1⟩⟩ = true := by decide +kernel

theorem node00011 : powered 10 85 3 6 ⟨[8,4,3,2,1,0],287,8,⟨2,3,2⟩,⟨4,8,1⟩⟩ = true := by decide +kernel

theorem node00012 : powered 10 85 3 7 ⟨[8,4,2,1,0],279,2,⟨4,8,1⟩,⟨2,4,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[16,8,4,2,1,0],65815,2,⟨8,16,2⟩,⟨4,8,1⟩⟩,
      ⟨[12,8,4,2,1,0],4375,3,⟨8,12,2⟩,⟨4,8,1⟩⟩,
      ⟨[10,8,4,2,1,0],1303,4,⟨8,10,2⟩,⟨4,8,1⟩⟩,
      ⟨[9,8,4,2,1,0],791,5,⟨8,9,2⟩,⟨4,8,1⟩⟩,
      ⟨[8,6,4,2,1,0],343,6,⟨4,6,2⟩,⟨4,8,1⟩⟩,
      ⟨[8,5,4,2,1,0],311,7,⟨4,5,2⟩,⟨4,8,1⟩⟩,
      ⟨[8,4,3,2,1,0],287,8,⟨4,3,2⟩,⟨4,8,1⟩⟩,
      ⟨[8,4,3,2,1,0],287,8,⟨2,3,2⟩,⟨4,8,1⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00000 (powerCons node00001 (powerCons node00002 (powerCons node00003 (powerCons node00006 (powerCons node00009 (powerCons node00010 (powerCons node00011 powerNil))))))))

theorem node00013 : powered 10 85 3 6 ⟨[12,6,4,2,1,0],4183,3,⟨6,12,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

theorem node00014 : powered 10 85 3 6 ⟨[10,6,4,2,1,0],1111,5,⟨6,10,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

end MF25.PrefixFreedom.Screen.M10L85H3
