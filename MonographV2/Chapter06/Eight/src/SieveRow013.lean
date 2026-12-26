import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_48 : sieve roster 3 [(8,4,12),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_52 : sieve roster 3 [(7,6,13),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_54 : sieve roster 3 [(6,6,12),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_55 : sieve roster 3 [(8,4,12),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
