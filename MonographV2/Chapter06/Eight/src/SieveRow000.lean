import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_0 : sieve roster 3 [(8,8,16),(4,4,8),(2,2,4),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_1 : sieve roster 3 [(8,8,16),(4,4,8),(3,1,4),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_2 : sieve roster 3 [(7,7,14),(5,2,7),(3,2,5),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_3 : sieve roster 3 [(8,5,13),(5,3,8),(3,2,5),(2,1,3),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
