import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_19 : sieve roster 3 [(6,2,8),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_21 : sieve roster 3 [(6,6,8),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_28 : sieve roster 3 [(7,7,14),(4,3,7),(2,1,3),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_30 : sieve roster 3 [(7,7,14),(4,3,7),(2,2,3),(2,2,4),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
