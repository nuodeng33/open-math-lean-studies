import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_85 : sieve roster 3 [(6,6,12),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_86 : sieve roster 3 [(8,4,12),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_89 : sieve roster 3 [(8,8,16),(4,4,3),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_91 : sieve roster 3 [(8,5,13),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
