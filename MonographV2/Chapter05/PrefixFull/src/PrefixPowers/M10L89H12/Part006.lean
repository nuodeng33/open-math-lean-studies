import PrefixPowerSplit
import PrefixPowers.M10L89H12.Part004
import PrefixPowers.M10L89H12.Part005

namespace MF25.PrefixFreedom.Screen.M10L89H12

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node00378 : powered 10 89 12 4 ⟨[18,17,12,6,4,2,1,0],397399,7,⟨12,17,4⟩,⟨12,18,3⟩⟩ = true := by decide +kernel

theorem node00379 : powered 10 89 12 4 ⟨[18,16,12,6,4,2,1,0],331863,7,⟨12,16,4⟩,⟨12,18,3⟩⟩ = true := by decide +kernel

theorem node00380 : powered 10 89 12 4 ⟨[18,15,12,6,4,2,1,0],299095,8,⟨12,15,4⟩,⟨12,18,3⟩⟩ = true := by decide +kernel

theorem node00381 : powered 10 89 12 4 ⟨[18,14,12,6,4,2,1,0],282711,8,⟨12,14,4⟩,⟨12,18,3⟩⟩ = true := by decide +kernel

theorem node00382 : powered 10 89 12 4 ⟨[18,16,12,6,4,2,1,0],331863,8,⟨12,16,4⟩,⟨12,18,3⟩⟩ = true := by decide +kernel

theorem node00383 : powered 10 89 12 4 ⟨[18,12,11,6,4,2,1,0],268375,8,⟨6,11,4⟩,⟨12,18,3⟩⟩ = true := by decide +kernel

theorem node00384 : powered 10 89 12 5 ⟨[18,12,6,4,2,1,0],266327,4,⟨12,18,3⟩,⟨6,12,3⟩⟩ = true := by
  exact powerSplit (n:=4)
    [⟨[36,18,12,6,4,2,1,0],68719743063,4,⟨18,36,4⟩,⟨12,18,3⟩⟩,
      ⟨[30,18,12,6,4,2,1,0],1074008151,5,⟨18,30,4⟩,⟨12,18,3⟩⟩,
      ⟨[24,18,12,6,4,2,1,0],17043543,6,⟨18,24,4⟩,⟨12,18,3⟩⟩,
      ⟨[22,18,12,6,4,2,1,0],4460631,7,⟨18,22,4⟩,⟨12,18,3⟩⟩,
      ⟨[20,18,12,6,4,2,1,0],1314903,8,⟨18,20,4⟩,⟨12,18,3⟩⟩,
      ⟨[24,18,12,6,4,2,1,0],17043543,6,⟨12,24,4⟩,⟨12,18,3⟩⟩,
      ⟨[18,17,12,6,4,2,1,0],397399,7,⟨12,17,4⟩,⟨12,18,3⟩⟩,
      ⟨[18,16,12,6,4,2,1,0],331863,7,⟨12,16,4⟩,⟨12,18,3⟩⟩,
      ⟨[18,15,12,6,4,2,1,0],299095,8,⟨12,15,4⟩,⟨12,18,3⟩⟩,
      ⟨[18,14,12,6,4,2,1,0],282711,8,⟨12,14,4⟩,⟨12,18,3⟩⟩,
      ⟨[18,16,12,6,4,2,1,0],331863,8,⟨12,16,4⟩,⟨12,18,3⟩⟩,
      ⟨[18,12,11,6,4,2,1,0],268375,8,⟨6,11,4⟩,⟨12,18,3⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00372 (powerCons node00373 (powerCons node00374 (powerCons node00375 (powerCons node00376 (powerCons node00377 (powerCons node00378 (powerCons node00379 (powerCons node00380 (powerCons node00381 (powerCons node00382 (powerCons node00383 powerNil))))))))))))

theorem node00385 : powered 10 89 12 5 ⟨[16,12,6,4,2,1,0],69719,5,⟨12,16,3⟩,⟨6,12,3⟩⟩ = true := by decide +kernel

theorem node00386 : powered 10 89 12 5 ⟨[14,12,6,4,2,1,0],20567,6,⟨12,14,3⟩,⟨6,12,3⟩⟩ = true := by decide +kernel

theorem node00387 : powered 10 89 12 5 ⟨[13,12,6,4,2,1,0],12375,7,⟨12,13,3⟩,⟨6,12,3⟩⟩ = true := by decide +kernel

theorem node00388 : powered 10 89 12 5 ⟨[12,10,6,4,2,1,0],5207,6,⟨6,10,3⟩,⟨6,12,3⟩⟩ = true := by decide +kernel

theorem node00389 : powered 10 89 12 6 ⟨[12,6,4,2,1,0],4183,3,⟨6,12,3⟩,⟨4,6,1⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[24,12,6,4,2,1,0],16781399,3,⟨12,24,3⟩,⟨6,12,3⟩⟩,
      ⟨[18,12,6,4,2,1,0],266327,4,⟨12,18,3⟩,⟨6,12,3⟩⟩,
      ⟨[16,12,6,4,2,1,0],69719,5,⟨12,16,3⟩,⟨6,12,3⟩⟩,
      ⟨[14,12,6,4,2,1,0],20567,6,⟨12,14,3⟩,⟨6,12,3⟩⟩,
      ⟨[13,12,6,4,2,1,0],12375,7,⟨12,13,3⟩,⟨6,12,3⟩⟩,
      ⟨[12,10,6,4,2,1,0],5207,6,⟨6,10,3⟩,⟨6,12,3⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00359 (powerCons node00384 (powerCons node00385 (powerCons node00386 (powerCons node00387 (powerCons node00388 powerNil))))))

theorem node00390 : powered 10 89 12 6 ⟨[10,6,4,2,1,0],1111,5,⟨6,10,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

theorem node00391 : powered 10 89 12 6 ⟨[8,6,4,2,1,0],343,6,⟨6,8,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

theorem node00392 : powered 10 89 12 6 ⟨[7,6,4,2,1,0],215,7,⟨6,7,3⟩,⟨4,6,1⟩⟩ = true := by decide +kernel

theorem node00393 : powered 10 89 12 7 ⟨[6,4,2,1,0],87,3,⟨4,6,1⟩,⟨2,4,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[12,6,4,2,1,0],4183,3,⟨6,12,3⟩,⟨4,6,1⟩⟩,
      ⟨[10,6,4,2,1,0],1111,5,⟨6,10,3⟩,⟨4,6,1⟩⟩,
      ⟨[8,6,4,2,1,0],343,6,⟨6,8,3⟩,⟨4,6,1⟩⟩,
      ⟨[7,6,4,2,1,0],215,7,⟨6,7,3⟩,⟨4,6,1⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00389 (powerCons node00390 (powerCons node00391 (powerCons node00392 powerNil))))

theorem node00394 : powered 10 89 12 6 ⟨[10,5,4,2,1,0],1079,5,⟨5,10,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00395 : powered 10 89 12 6 ⟨[9,5,4,2,1,0],567,6,⟨5,9,4⟩,⟨4,5,1⟩⟩ = true := by decide +kernel

theorem node00396 : powered 10 89 12 7 ⟨[5,4,2,1,0],55,4,⟨4,5,1⟩,⟨2,4,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[10,5,4,2,1,0],1079,5,⟨5,10,4⟩,⟨4,5,1⟩⟩,
      ⟨[9,5,4,2,1,0],567,6,⟨5,9,4⟩,⟨4,5,1⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00394 (powerCons node00395 powerNil))

theorem node00397 : powered 10 89 12 7 ⟨[4,3,2,1,0],31,5,⟨2,3,1⟩,⟨2,4,0⟩⟩ = true := by decide +kernel

theorem node00398 : powered 10 89 12 8 ⟨[4,2,1,0],23,1,⟨2,4,0⟩,⟨1,2,0⟩⟩ = true := by
  exact powerSplit (n:=7)
    [⟨[8,4,2,1,0],279,2,⟨4,8,1⟩,⟨2,4,0⟩⟩,
      ⟨[6,4,2,1,0],87,3,⟨4,6,1⟩,⟨2,4,0⟩⟩,
      ⟨[5,4,2,1,0],55,4,⟨4,5,1⟩,⟨2,4,0⟩⟩,
      ⟨[4,3,2,1,0],31,5,⟨2,3,1⟩,⟨2,4,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00308 (powerCons node00393 (powerCons node00396 (powerCons node00397 powerNil))))

theorem node00399 : powered 10 89 12 4 ⟨[48,24,12,6,3,2,1,0],281474993492047,4,⟨24,48,4⟩,⟨12,24,4⟩⟩ = true := by decide +kernel

theorem node00400 : powered 10 89 12 4 ⟨[36,24,12,6,3,2,1,0],68736258127,5,⟨24,36,4⟩,⟨12,24,4⟩⟩ = true := by decide +kernel

theorem node00401 : powered 10 89 12 4 ⟨[30,24,12,6,3,2,1,0],1090523215,6,⟨24,30,4⟩,⟨12,24,4⟩⟩ = true := by decide +kernel

theorem node00402 : powered 10 89 12 4 ⟨[27,24,12,6,3,2,1,0],150999119,7,⟨24,27,4⟩,⟨12,24,4⟩⟩ = true := by decide +kernel

theorem node00403 : powered 10 89 12 4 ⟨[24,18,12,6,3,2,1,0],17043535,6,⟨12,18,4⟩,⟨12,24,4⟩⟩ = true := by decide +kernel

theorem node00404 : powered 10 89 12 4 ⟨[24,15,12,6,3,2,1,0],16814159,7,⟨12,15,4⟩,⟨12,24,4⟩⟩ = true := by decide +kernel

theorem node00405 : powered 10 89 12 4 ⟨[24,18,12,6,3,2,1,0],17043535,7,⟨12,18,4⟩,⟨12,24,4⟩⟩ = true := by decide +kernel

theorem node00406 : powered 10 89 12 5 ⟨[24,12,6,3,2,1,0],16781391,4,⟨12,24,4⟩,⟨6,12,4⟩⟩ = true := by
  exact powerSplit (n:=4)
    [⟨[48,24,12,6,3,2,1,0],281474993492047,4,⟨24,48,4⟩,⟨12,24,4⟩⟩,
      ⟨[36,24,12,6,3,2,1,0],68736258127,5,⟨24,36,4⟩,⟨12,24,4⟩⟩,
      ⟨[30,24,12,6,3,2,1,0],1090523215,6,⟨24,30,4⟩,⟨12,24,4⟩⟩,
      ⟨[27,24,12,6,3,2,1,0],150999119,7,⟨24,27,4⟩,⟨12,24,4⟩⟩,
      ⟨[24,18,12,6,3,2,1,0],17043535,6,⟨12,18,4⟩,⟨12,24,4⟩⟩,
      ⟨[24,15,12,6,3,2,1,0],16814159,7,⟨12,15,4⟩,⟨12,24,4⟩⟩,
      ⟨[24,18,12,6,3,2,1,0],17043535,7,⟨12,18,4⟩,⟨12,24,4⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00399 (powerCons node00400 (powerCons node00401 (powerCons node00402 (powerCons node00403 (powerCons node00404 (powerCons node00405 powerNil)))))))

theorem node00407 : powered 10 89 12 5 ⟨[18,12,6,3,2,1,0],266319,5,⟨12,18,4⟩,⟨6,12,4⟩⟩ = true := by decide +kernel

theorem node00408 : powered 10 89 12 5 ⟨[15,12,6,3,2,1,0],36943,6,⟨12,15,4⟩,⟨6,12,4⟩⟩ = true := by decide +kernel

theorem node00409 : powered 10 89 12 5 ⟨[14,12,6,3,2,1,0],20559,7,⟨12,14,4⟩,⟨6,12,4⟩⟩ = true := by decide +kernel

theorem node00410 : powered 10 89 12 6 ⟨[12,6,3,2,1,0],4175,4,⟨6,12,4⟩,⟨3,6,2⟩⟩ = true := by
  exact powerSplit (n:=5)
    [⟨[24,12,6,3,2,1,0],16781391,4,⟨12,24,4⟩,⟨6,12,4⟩⟩,
      ⟨[18,12,6,3,2,1,0],266319,5,⟨12,18,4⟩,⟨6,12,4⟩⟩,
      ⟨[15,12,6,3,2,1,0],36943,6,⟨12,15,4⟩,⟨6,12,4⟩⟩,
      ⟨[14,12,6,3,2,1,0],20559,7,⟨12,14,4⟩,⟨6,12,4⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00406 (powerCons node00407 (powerCons node00408 (powerCons node00409 powerNil))))

theorem node00411 : powered 10 89 12 6 ⟨[9,6,3,2,1,0],591,6,⟨6,9,4⟩,⟨3,6,2⟩⟩ = true := by decide +kernel

theorem node00412 : powered 10 89 12 7 ⟨[6,3,2,1,0],79,4,⟨3,6,2⟩,⟨2,3,0⟩⟩ = true := by
  exact powerSplit (n:=6)
    [⟨[12,6,3,2,1,0],4175,4,⟨6,12,4⟩,⟨3,6,2⟩⟩,
      ⟨[9,6,3,2,1,0],591,6,⟨6,9,4⟩,⟨3,6,2⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00410 (powerCons node00411 powerNil))

theorem node00413 : powered 10 89 12 7 ⟨[5,3,2,1,0],47,5,⟨3,5,2⟩,⟨2,3,0⟩⟩ = true := by decide +kernel

theorem node00414 : powered 10 89 12 7 ⟨[4,3,2,1,0],31,6,⟨3,4,2⟩,⟨2,3,0⟩⟩ = true := by decide +kernel

theorem node00415 : powered 10 89 12 7 ⟨[4,3,2,1,0],31,6,⟨2,4,2⟩,⟨2,3,0⟩⟩ = true := by decide +kernel

theorem node00416 : powered 10 89 12 8 ⟨[3,2,1,0],15,2,⟨2,3,0⟩,⟨1,2,0⟩⟩ = true := by
  exact powerSplit (n:=7)
    [⟨[6,3,2,1,0],79,4,⟨3,6,2⟩,⟨2,3,0⟩⟩,
      ⟨[5,3,2,1,0],47,5,⟨3,5,2⟩,⟨2,3,0⟩⟩,
      ⟨[4,3,2,1,0],31,6,⟨3,4,2⟩,⟨2,3,0⟩⟩,
      ⟨[4,3,2,1,0],31,6,⟨2,4,2⟩,⟨2,3,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00412 (powerCons node00413 (powerCons node00414 (powerCons node00415 powerNil))))

theorem node00417 : powered 10 89 12 9 ⟨[2,1,0],7,0,⟨1,2,0⟩,⟨0,0,0⟩⟩ = true := by
  exact powerSplit (n:=8)
    [⟨[4,2,1,0],23,1,⟨2,4,0⟩,⟨1,2,0⟩⟩,
      ⟨[3,2,1,0],15,2,⟨2,3,0⟩,⟨1,2,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00398 (powerCons node00416 powerNil))

theorem node00418 : powered 10 89 12 10 ⟨[1,0],3,0,⟨0,0,0⟩,⟨0,0,0⟩⟩ = true := by
  exact powerSplit (n:=9)
    [⟨[2,1,0],7,0,⟨1,2,0⟩,⟨0,0,0⟩⟩]
    (by decide) (by decide +kernel) (powerCons node00417 powerNil)

theorem checked : excludesTight 10 89 12 = true := node00418

end MF25.PrefixFreedom.Screen.M10L89H12
