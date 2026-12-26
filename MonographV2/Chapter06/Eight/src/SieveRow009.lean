import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_4 : sieve roster 3 [(8,8,16),(5,3,8),(3,2,5),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_6 : sieve roster 3 [(10,3,13),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_10 : sieve roster 3 [(7,7,14),(6,1,7),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_12 : sieve roster 3 [(8,6,14),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
