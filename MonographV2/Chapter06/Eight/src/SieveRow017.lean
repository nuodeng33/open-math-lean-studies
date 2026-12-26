import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_93 : sieve roster 3 [(6,6,12),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_94 : sieve roster 3 [(8,4,12),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_98 : sieve roster 3 [(8,4,12),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_101 : sieve roster 3 [(9,2,11),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
