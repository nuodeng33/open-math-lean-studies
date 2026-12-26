import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_90 : sieve roster 3 [(8,4,12),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_97 : sieve roster 3 [(8,2,10),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_100 : sieve roster 3 [(9,1,10),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_105 : sieve roster 3 [(4,4,7),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
