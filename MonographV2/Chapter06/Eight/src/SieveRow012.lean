import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_35 : sieve roster 3 [(7,7,14),(5,2,7),(4,1,5),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_37 : sieve roster 3 [(9,4,13),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_43 : sieve roster 3 [(10,2,12),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_47 : sieve roster 3 [(6,6,12),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
