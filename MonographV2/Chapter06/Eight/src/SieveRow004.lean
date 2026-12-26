import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_42 : sieve roster 3 [(10,1,11),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_51 : sieve roster 3 [(6,6,12),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_58 : sieve roster 3 [(4,4,8),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by decide +kernel
theorem row5_59 : sieve roster 3 [(6,2,8),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by decide +kernel
end MF25.ChapterSix.Table56
