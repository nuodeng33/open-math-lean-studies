import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_32 : sieve roster 3 [(8,4,12),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_36 : sieve roster 3 [(9,2,11),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_40 : sieve roster 3 [(5,4,9),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_41 : sieve roster 3 [(5,5,9),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
