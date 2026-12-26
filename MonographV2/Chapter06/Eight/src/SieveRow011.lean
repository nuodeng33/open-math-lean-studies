import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_23 : sieve roster 3 [(12,1,13),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_29 : sieve roster 3 [(8,8,16),(4,4,8),(2,1,3),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_31 : sieve roster 3 [(8,8,16),(4,4,8),(2,2,3),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_33 : sieve roster 3 [(8,5,13),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
