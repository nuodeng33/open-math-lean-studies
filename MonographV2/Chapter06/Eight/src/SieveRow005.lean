import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_60 : sieve roster 3 [(6,4,8),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_69 : sieve roster 3 [(6,1,7),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_72 : sieve roster 3 [(6,6,7),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_82 : sieve roster 3 [(8,4,12),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
