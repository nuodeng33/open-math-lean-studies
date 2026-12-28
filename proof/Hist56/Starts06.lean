module
public import Hist56.Cuts
public import Hist56.ThreeSquares

@[expose] public section

-- SieveRow006.lean
section
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_90 : sieve roster 3 [(8,4,12),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_97 : sieve roster 3 [(8,2,10),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_100 : sieve roster 3 [(9,1,10),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_105 : sieve roster 3 [(4,4,7),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
end

-- SieveRow007.lean
section
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_106 : sieve roster 3 [(8,1,9),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_107 : sieve roster 3 [(8,2,7),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_116 : sieve roster 3 [(4,2,6),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_117 : sieve roster 3 [(4,4,6),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
end

-- SieveRow008.lean
section
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_121 : sieve roster 3 [(8,4,6),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_132 : sieve roster 3 [(4,1,5),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_134 : sieve roster 3 [(4,4,5),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_140 : sieve roster 3 [(8,8,5),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
end

-- SieveRow009.lean
section
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_4 : sieve roster 3 [(8,8,16),(5,3,8),(3,2,5),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_6 : sieve roster 3 [(10,3,13),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_10 : sieve roster 3 [(7,7,14),(6,1,7),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_12 : sieve roster 3 [(8,6,14),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
end

-- SieveRow010.lean
section
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_14 : sieve roster 3 [(6,6,12),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_16 : sieve roster 3 [(9,3,12),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_20 : sieve roster 3 [(6,3,9),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_22 : sieve roster 3 [(6,6,9),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
end

-- SieveRow011.lean
section
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_23 : sieve roster 3 [(12,1,13),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_29 : sieve roster 3 [(8,8,16),(4,4,8),(2,1,3),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_31 : sieve roster 3 [(8,8,16),(4,4,8),(2,2,3),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_33 : sieve roster 3 [(8,5,13),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
end
