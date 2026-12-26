import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_106 : sieve roster 3 [(8,1,9),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_107 : sieve roster 3 [(8,2,7),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_116 : sieve roster 3 [(4,2,6),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_117 : sieve roster 3 [(4,4,6),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
