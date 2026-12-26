import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_14 : sieve roster 3 [(6,6,12),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_16 : sieve roster 3 [(9,3,12),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_20 : sieve roster 3 [(6,3,9),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_22 : sieve roster 3 [(6,6,9),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
