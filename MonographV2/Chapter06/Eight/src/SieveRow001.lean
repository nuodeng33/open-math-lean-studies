import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_5 : sieve roster 3 [(10,2,12),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_9 : sieve roster 3 [(7,6,13),(6,1,7),(3,3,6),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_11 : sieve roster 3 [(6,6,12),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by decide +kernel
theorem row5_15 : sieve roster 3 [(9,2,11),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
