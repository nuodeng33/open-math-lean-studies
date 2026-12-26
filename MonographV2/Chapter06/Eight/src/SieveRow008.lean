import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_121 : sieve roster 3 [(8,4,6),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_132 : sieve roster 3 [(4,1,5),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_134 : sieve roster 3 [(4,4,5),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_140 : sieve roster 3 [(8,8,5),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
