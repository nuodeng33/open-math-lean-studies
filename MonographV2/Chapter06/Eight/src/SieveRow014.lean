import KernelSieve
import CutSieve
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row5_61 : sieve roster 3 [(6,4,9),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_63 : sieve roster 3 [(10,1,11),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_68 : sieve roster 3 [(4,4,8),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
theorem row5_70 : sieve roster 3 [(6,2,8),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by rw [←sieveK_eq]; decide +kernel
end MF25.ChapterSix.Table56
