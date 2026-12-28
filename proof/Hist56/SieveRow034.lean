module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow034.lean
section
namespace MF25.ChapterSix.Table56
namespace GP126
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12} 8 8 16 ≤ 5 := (cost_packed {0,1,2,4,8,12} 8 8 16 0 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,4,8,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,12,16} 8 8 11 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 11).trans (by decide +kernel)
theorem C2 : cash [(8,8,11),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F1
theorem T6_484 : sieve roster 2 [(8,8,11),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,16} 8 8 13 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 13).trans (by decide +kernel)
theorem C3 : cash [(8,8,13),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F2
theorem T6_485 : sieve roster 2 [(8,8,13),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,12,16} 8 8 14 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 14).trans (by decide +kernel)
theorem C4 : cash [(8,8,14),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F3
theorem T6_486 : sieve roster 2 [(8,8,14),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,12,16} 8 8 15 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 15).trans (by decide +kernel)
theorem C5 : cash [(8,8,15),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F4
theorem T6_487 : sieve roster 2 [(8,8,15),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem C6 : cash [(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F5 : fee56 {0,1,2,4,8,12,16} 12 4 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,16} 12 4 11).trans (by decide +kernel)
theorem C7 : cash [(12,4,11),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C6 F5
theorem T6_488 : sieve roster 2 [(12,4,11),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,12,16} 12 4 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,16} 12 4 13).trans (by decide +kernel)
theorem C8 : cash [(12,4,13),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C6 F6
theorem T6_489 : sieve roster 2 [(12,4,13),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,12,16} 12 4 14 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 12 4 14).trans (by decide +kernel)
theorem C9 : cash [(12,4,14),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F7
theorem T6_490 : sieve roster 2 [(12,4,14),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,12,16} 12 4 15 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 12 4 15).trans (by decide +kernel)
theorem C10 : cash [(12,4,15),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F8
theorem T6_491 : sieve roster 2 [(12,4,15),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,8,12,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C11 : cash [(16,2,18),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C6 F9
theorem T6_494 : sieve roster 2 [(16,2,18),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,16} 12 8 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16} 12 8 20).trans (by decide +kernel)
theorem C12 : cash [(12,8,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,8,12,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,20} 20 16 36).trans (by decide +kernel)
theorem C13 : cash [(20,16,36),(12,8,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C12 F11
theorem T7_1689 : sieve roster 1 [(20,16,36),(12,8,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,16} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16} 12 12 24).trans (by decide +kernel)
theorem C14 : cash [(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F12
theorem F13 : fee56 {0,1,2,4,8,12,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,24} 16 16 32).trans (by decide +kernel)
theorem C15 : cash [(16,16,32),(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C14 F13
theorem T7_1691 : sieve roster 1 [(16,16,32),(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,12,16,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,24} 24 12 36).trans (by decide +kernel)
theorem C16 : cash [(24,12,36),(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C14 F14
theorem T7_1692 : sieve roster 1 [(24,12,36),(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,12,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16} 16 4 20).trans (by decide +kernel)
theorem C17 : cash [(16,4,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F15
theorem C18 : cash [(20,16,36),(16,4,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C17 F11
theorem T7_1696 : sieve roster 1 [(20,16,36),(16,4,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,12,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16} 16 8 24).trans (by decide +kernel)
theorem C19 : cash [(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F16
theorem C20 : cash [(16,16,32),(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C19 F13
theorem T7_1698 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem C21 : cash [(24,12,36),(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C19 F14
theorem T7_1699 : sieve roster 1 [(24,12,36),(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem C22 : cash [(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F17 : fee56 {0,1,2,4,8,12,16,28} 16 12 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 15).trans (by decide +kernel)
theorem C23 : cash [(16,12,15),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F17
theorem T7_1702 : sieve roster 1 [(16,12,15),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,12,16,28} 16 12 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 17).trans (by decide +kernel)
theorem C24 : cash [(16,12,17),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F18
theorem T7_1703 : sieve roster 1 [(16,12,17),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,12,16,28} 16 12 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 18).trans (by decide +kernel)
theorem C25 : cash [(16,12,18),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F19
theorem T7_1704 : sieve roster 1 [(16,12,18),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,12,16,28} 16 12 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 19).trans (by decide +kernel)
theorem C26 : cash [(16,12,19),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F20
theorem T7_1705 : sieve roster 1 [(16,12,19),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,12,16,28} 16 12 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 20).trans (by decide +kernel)
theorem C27 : cash [(16,12,20),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F21
theorem T7_1706 : sieve roster 1 [(16,12,20),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,12,16,28} 16 12 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 21).trans (by decide +kernel)
theorem C28 : cash [(16,12,21),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F22
theorem T7_1707 : sieve roster 1 [(16,12,21),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,12,16,28} 16 12 22 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 22).trans (by decide +kernel)
theorem C29 : cash [(16,12,22),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F23
theorem T7_1708 : sieve roster 1 [(16,12,22),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,12,16,28} 16 12 23 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 23).trans (by decide +kernel)
theorem C30 : cash [(16,12,23),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C22 F24
theorem T7_1709 : sieve roster 1 [(16,12,23),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,12,16} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16} 16 12 28).trans (by decide +kernel)
theorem C31 : cash [(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F25
theorem F26 : fee56 {0,1,2,4,8,12,16,28} 16 12 24 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,28} 16 12 24).trans (by decide +kernel)
theorem C32 : cash [(16,12,24),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C31 F26
theorem T7_1710 : sieve roster 1 [(16,12,24),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,12,16,28} 16 12 25 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,28} 16 12 25).trans (by decide +kernel)
theorem C33 : cash [(16,12,25),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C31 F27
theorem T7_1711 : sieve roster 1 [(16,12,25),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,12,16,28} 16 12 26 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,28} 16 12 26).trans (by decide +kernel)
theorem C34 : cash [(16,12,26),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C31 F28
theorem T7_1712 : sieve roster 1 [(16,12,26),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,12,16,28} 16 12 27 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,28} 16 12 27).trans (by decide +kernel)
theorem C35 : cash [(16,12,27),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C31 F29
theorem T7_1713 : sieve roster 1 [(16,12,27),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,12,16,28} 28 8 36 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,28} 28 8 36).trans (by decide +kernel)
theorem C36 : cash [(28,8,36),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C31 F30
theorem T7_1715 : sieve roster 1 [(28,8,36),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,8,12,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16} 16 16 32).trans (by decide +kernel)
theorem C37 : cash [(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F31
theorem F32 : fee56 {0,1,2,4,8,12,16,32} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 12 12 24).trans (by decide +kernel)
theorem C38 : cash [(12,12,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F32
theorem T7_1719 : sieve roster 1 [(12,12,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,12,16,32} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 16 8 24).trans (by decide +kernel)
theorem C39 : cash [(16,8,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F33
theorem T7_1720 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem C40 : cash [(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F34 : fee56 {0,1,2,4,8,12,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 14).trans (by decide +kernel)
theorem C41 : cash [(16,16,14),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C40 F34
theorem T7_1722 : sieve roster 1 [(16,16,14),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,12,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 15).trans (by decide +kernel)
theorem C42 : cash [(16,16,15),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C40 F35
theorem T7_1723 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,8,12,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 17).trans (by decide +kernel)
theorem C43 : cash [(16,16,17),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C40 F36
theorem T7_1724 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,12,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 18).trans (by decide +kernel)
theorem C44 : cash [(16,16,18),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C40 F37
theorem T7_1725 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,8,12,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 19).trans (by decide +kernel)
theorem C45 : cash [(16,16,19),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C40 F38
theorem T7_1726 : sieve roster 1 [(16,16,19),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,8,12,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 20).trans (by decide +kernel)
theorem C46 : cash [(16,16,20),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F39
theorem T7_1727 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,8,12,16,32} 16 16 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 21).trans (by decide +kernel)
theorem C47 : cash [(16,16,21),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F40
theorem T7_1728 : sieve roster 1 [(16,16,21),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,8,12,16,32} 16 16 22 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 22).trans (by decide +kernel)
theorem C48 : cash [(16,16,22),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F41
theorem T7_1729 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,4,8,12,16,32} 16 16 23 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 23).trans (by decide +kernel)
theorem C49 : cash [(16,16,23),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F42
theorem T7_1730 : sieve roster 1 [(16,16,23),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,8,12,16,32} 32 4 36 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 32 4 36).trans (by decide +kernel)
theorem C50 : cash [(32,4,36),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F43
theorem T7_1733 : sieve roster 1 [(32,4,36),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem L8_442 : sieve roster 0 [(28,28,56),(28,16,44),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_443 : sieve roster 0 [(28,16,44),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_444 : sieve roster 0 [(28,28,18),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_445 : sieve roster 0 [(28,28,19),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_446 : sieve roster 0 [(28,28,20),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_447 : sieve roster 0 [(28,28,21),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_448 : sieve roster 0 [(28,28,22),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_449 : sieve roster 0 [(28,28,23),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_450 : sieve roster 0 [(28,28,24),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_451 : sieve roster 0 [(28,28,25),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_452 : sieve roster 0 [(28,28,26),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_453 : sieve roster 0 [(28,28,27),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_454 : sieve roster 0 [(28,28,29),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_455 : sieve roster 0 [(28,28,30),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_456 : sieve roster 0 [(28,28,31),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_457 : sieve roster 0 [(28,28,32),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_458 : sieve roster 0 [(28,28,36),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_459 : sieve roster 0 [(28,28,40),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_460 : sieve roster 0 [(28,28,44),(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F44 : fee56 {0,1,2,4,8,12,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 24).trans (by decide +kernel)
theorem C51 : cash [(16,16,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F44
theorem F45 : fee56 {0,1,2,4,8,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C52 : cash [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C51 F45
theorem L8_461 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C52 (by decide +kernel)
theorem F46 : fee56 {0,1,2,4,8,12,16,32} 16 16 28 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 28).trans (by decide +kernel)
theorem C53 : cash [(16,16,28),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C37 F46
theorem F47 : fee56 {0,1,2,4,8,12,16,28,32} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,28,32} 28 28 56).trans (by decide +kernel)
theorem C54 : cash [(28,28,56),(16,16,28),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,28,32}) (by decide +kernel) C53 F47
theorem L8_462 : sieve roster 0 [(28,28,56),(16,16,28),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C54 (by decide +kernel)
theorem T7_1690 : sieve roster 1 [(20,20,40),(12,8,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1693 : sieve roster 1 [(24,16,40),(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1694 : sieve roster 1 [(24,24,48),(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1697 : sieve roster 1 [(20,20,40),(16,4,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1700 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1701 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1714 : sieve roster 1 [(16,16,32),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1716 : sieve roster 1 [(28,12,40),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,40}) (ds:=[0,1,2,4,8,12,16,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1717 : sieve roster 1 [(28,16,44),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,44}) (ds:=[0,1,2,4,8,12,16,28,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_442
theorem T7_1718 : sieve roster 1 [(28,28,56),(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,56}) (ds:=[0,1,2,4,8,12,16,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,16,44),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,36),(28,28,40),(28,28,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_443
  · exact L8_444
  · exact L8_445
  · exact L8_446
  · exact L8_447
  · exact L8_448
  · exact L8_449
  · exact L8_450
  · exact L8_451
  · exact L8_452
  · exact L8_453
  · exact L8_454
  · exact L8_455
  · exact L8_456
  · exact L8_457
  · exact L8_458
  · exact L8_459
  · exact L8_460
theorem T7_1721 : sieve roster 1 [(16,12,28),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1731 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_461
theorem T7_1732 : sieve roster 1 [(16,16,28),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_462
theorem T7_1734 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,40}) (ds:=[0,1,2,4,8,12,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1735 : sieve roster 1 [(32,12,44),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,44}) (ds:=[0,1,2,4,8,12,16,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1736 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1737 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_492 : sieve roster 2 [(12,8,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1689
  · exact T7_1690
theorem T6_493 : sieve roster 2 [(12,12,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1691
  · exact T7_1692
  · exact T7_1693
  · exact T7_1694
theorem T6_495 : sieve roster 2 [(16,4,20),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1696
  · exact T7_1697
theorem T6_496 : sieve roster 2 [(16,8,24),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1698
  · exact T7_1699
  · exact T7_1700
  · exact T7_1701
theorem T6_497 : sieve roster 2 [(16,12,28),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28}) (ds:=[0,1,2,4,8,12,16,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,15),(16,12,17),(16,12,18),(16,12,19),(16,12,20),(16,12,21),(16,12,22),(16,12,23),(16,12,24),(16,12,25),(16,12,26),(16,12,27),(16,16,32),(28,8,36),(28,12,40),(28,16,44),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1702
  · exact T7_1703
  · exact T7_1704
  · exact T7_1705
  · exact T7_1706
  · exact T7_1707
  · exact T7_1708
  · exact T7_1709
  · exact T7_1710
  · exact T7_1711
  · exact T7_1712
  · exact T7_1713
  · exact T7_1714
  · exact T7_1715
  · exact T7_1716
  · exact T7_1717
  · exact T7_1718
theorem T6_498 : sieve roster 2 [(16,16,32),(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(16,8,24),(16,12,28),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,4,36),(32,8,40),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1719
  · exact T7_1720
  · exact T7_1721
  · exact T7_1722
  · exact T7_1723
  · exact T7_1724
  · exact T7_1725
  · exact T7_1726
  · exact T7_1727
  · exact T7_1728
  · exact T7_1729
  · exact T7_1730
  · exact T7_1731
  · exact T7_1732
  · exact T7_1733
  · exact T7_1734
  · exact T7_1735
  · exact T7_1736
  · exact T7_1737
theorem T5_126 : sieve roster 3 [(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16}) (ds:=[0,1,2,4,8,12,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,11),(8,8,13),(8,8,14),(8,8,15),(12,4,11),(12,4,13),(12,4,14),(12,4,15),(12,8,20),(12,12,24),(16,2,18),(16,4,20),(16,8,24),(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_484
  · exact T6_485
  · exact T6_486
  · exact T6_487
  · exact T6_488
  · exact T6_489
  · exact T6_490
  · exact T6_491
  · exact T6_492
  · exact T6_493
  · exact T6_494
  · exact T6_495
  · exact T6_496
  · exact T6_497
  · exact T6_498
theorem row5_126 : sieve roster 3 [(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_126
end GP126
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP129
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12,16} 12 4 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,16} 12 4 11).trans (by decide +kernel)
theorem C1 : cash [(12,4,11),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C0 F0
theorem T6_513 : sieve roster 2 [(12,4,11),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,8,12,16} 12 4 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,16} 12 4 13).trans (by decide +kernel)
theorem C2 : cash [(12,4,13),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C0 F1
theorem T6_514 : sieve roster 2 [(12,4,13),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,8,12,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(16,2,18),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C0 F2
theorem T6_519 : sieve roster 2 [(16,2,18),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,8,12,16,28} 16 12 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 15).trans (by decide +kernel)
theorem C5 : cash [(16,12,15),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F3
theorem T7_1791 : sieve roster 1 [(16,12,15),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,12,16,28} 16 12 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 17).trans (by decide +kernel)
theorem C6 : cash [(16,12,17),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F4
theorem T7_1792 : sieve roster 1 [(16,12,17),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,12,16,28} 16 12 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 18).trans (by decide +kernel)
theorem C7 : cash [(16,12,18),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F5
theorem T7_1793 : sieve roster 1 [(16,12,18),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,12,16,28} 16 12 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 19).trans (by decide +kernel)
theorem C8 : cash [(16,12,19),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F6
theorem T7_1794 : sieve roster 1 [(16,12,19),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,12,16,28} 16 12 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 20).trans (by decide +kernel)
theorem C9 : cash [(16,12,20),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F7
theorem T7_1795 : sieve roster 1 [(16,12,20),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,12,16,28} 16 12 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 21).trans (by decide +kernel)
theorem C10 : cash [(16,12,21),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F8
theorem T7_1796 : sieve roster 1 [(16,12,21),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,16,28} 16 12 22 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 22).trans (by decide +kernel)
theorem C11 : cash [(16,12,22),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F9
theorem T7_1797 : sieve roster 1 [(16,12,22),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,16,28} 16 12 23 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 23).trans (by decide +kernel)
theorem C12 : cash [(16,12,23),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F10
theorem T7_1798 : sieve roster 1 [(16,12,23),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem B0 : gpK [(16,12,25),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 25 [(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1800 : sieve roster 1 [(16,12,25),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(16,12,26),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 26 [(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1801 : sieve roster 1 [(16,12,26),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(16,12,27),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 27 [(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1802 : sieve roster 1 [(16,12,27),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem C13 : cash [(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F11 : fee56 {0,1,2,4,8,12,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 14).trans (by decide +kernel)
theorem C14 : cash [(16,16,14),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F11
theorem T7_1811 : sieve roster 1 [(16,16,14),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 15).trans (by decide +kernel)
theorem C15 : cash [(16,16,15),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F12
theorem T7_1812 : sieve roster 1 [(16,16,15),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,12,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 17).trans (by decide +kernel)
theorem C16 : cash [(16,16,17),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F13
theorem T7_1813 : sieve roster 1 [(16,16,17),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,12,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 18).trans (by decide +kernel)
theorem C17 : cash [(16,16,18),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F14
theorem T7_1814 : sieve roster 1 [(16,16,18),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,12,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 19).trans (by decide +kernel)
theorem C18 : cash [(16,16,19),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F15
theorem T7_1815 : sieve roster 1 [(16,16,19),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem L8_502 : sieve roster 0 [(28,28,56),(16,12,24),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_506 : sieve roster 0 [(28,28,56),(28,16,44),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_507 : sieve roster 0 [(28,16,44),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_508 : sieve roster 0 [(28,28,18),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_509 : sieve roster 0 [(28,28,19),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_510 : sieve roster 0 [(28,28,20),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_511 : sieve roster 0 [(28,28,21),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_512 : sieve roster 0 [(28,28,22),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_513 : sieve roster 0 [(28,28,23),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_514 : sieve roster 0 [(28,28,24),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_515 : sieve roster 0 [(28,28,25),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_516 : sieve roster 0 [(28,28,26),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_517 : sieve roster 0 [(28,28,27),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_518 : sieve roster 0 [(28,28,29),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_519 : sieve roster 0 [(28,28,30),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_520 : sieve roster 0 [(28,28,31),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_521 : sieve roster 0 [(28,28,32),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_522 : sieve roster 0 [(28,28,36),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_523 : sieve roster 0 [(28,28,40),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_524 : sieve roster 0 [(28,28,44),(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_525 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_526 : sieve roster 0 [(28,28,56),(16,16,28),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem T7_1770 : sieve roster 1 [(16,16,32),(8,8,11),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16,32}) (ds:=[0,1,2,4,8,11,12,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1771 : sieve roster 1 [(16,16,32),(8,8,13),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16,32}) (ds:=[0,1,2,4,8,12,13,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1772 : sieve roster 1 [(16,16,32),(8,8,14),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1773 : sieve roster 1 [(16,16,32),(8,8,15),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1776 : sieve roster 1 [(16,16,32),(12,4,14),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1777 : sieve roster 1 [(16,16,32),(12,4,15),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1778 : sieve roster 1 [(20,16,36),(12,8,20),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1779 : sieve roster 1 [(20,20,40),(12,8,20),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1780 : sieve roster 1 [(16,16,32),(12,12,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1781 : sieve roster 1 [(24,12,36),(12,12,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1782 : sieve roster 1 [(24,16,40),(12,12,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1783 : sieve roster 1 [(24,24,48),(12,12,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1785 : sieve roster 1 [(20,16,36),(16,4,20),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1786 : sieve roster 1 [(20,20,40),(16,4,20),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1787 : sieve roster 1 [(16,16,32),(16,8,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1788 : sieve roster 1 [(24,12,36),(16,8,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1789 : sieve roster 1 [(24,16,40),(16,8,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1790 : sieve roster 1 [(24,24,48),(16,8,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1799 : sieve roster 1 [(16,12,24),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,28}) (ds:=[0,1,2,4,8,12,16,24,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_502
theorem T7_1803 : sieve roster 1 [(16,16,32),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1804 : sieve roster 1 [(28,8,36),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,36}) (ds:=[0,1,2,4,8,12,16,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1805 : sieve roster 1 [(28,12,40),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,40}) (ds:=[0,1,2,4,8,12,16,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1806 : sieve roster 1 [(28,16,44),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,44}) (ds:=[0,1,2,4,8,12,16,28,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_506
theorem T7_1807 : sieve roster 1 [(28,28,56),(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,56}) (ds:=[0,1,2,4,8,12,16,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,16,44),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,36),(28,28,40),(28,28,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_507
  · exact L8_508
  · exact L8_509
  · exact L8_510
  · exact L8_511
  · exact L8_512
  · exact L8_513
  · exact L8_514
  · exact L8_515
  · exact L8_516
  · exact L8_517
  · exact L8_518
  · exact L8_519
  · exact L8_520
  · exact L8_521
  · exact L8_522
  · exact L8_523
  · exact L8_524
theorem T7_1808 : sieve roster 1 [(12,12,24),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1809 : sieve roster 1 [(16,8,24),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1810 : sieve roster 1 [(16,12,28),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1816 : sieve roster 1 [(16,16,20),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,32}) (ds:=[0,1,2,4,8,12,16,20,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1817 : sieve roster 1 [(16,16,21),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,21,32}) (ds:=[0,1,2,4,8,12,16,21,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1818 : sieve roster 1 [(16,16,22),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,22,32}) (ds:=[0,1,2,4,8,12,16,22,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1819 : sieve roster 1 [(16,16,23),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,23,32}) (ds:=[0,1,2,4,8,12,16,23,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1820 : sieve roster 1 [(16,16,24),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_525
theorem T7_1821 : sieve roster 1 [(16,16,28),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_526
theorem T7_1822 : sieve roster 1 [(32,4,36),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,36}) (ds:=[0,1,2,4,8,12,16,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1823 : sieve roster 1 [(32,8,40),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,40}) (ds:=[0,1,2,4,8,12,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1824 : sieve roster 1 [(32,12,44),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,44}) (ds:=[0,1,2,4,8,12,16,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1825 : sieve roster 1 [(32,16,48),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1826 : sieve roster 1 [(32,32,64),(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_509 : sieve roster 2 [(8,8,11),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16}) (ds:=[0,1,2,4,8,11,12,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1770
theorem T6_510 : sieve roster 2 [(8,8,13),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16}) (ds:=[0,1,2,4,8,12,13,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1771
theorem T6_511 : sieve roster 2 [(8,8,14),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1772
theorem T6_512 : sieve roster 2 [(8,8,15),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1773
theorem T6_515 : sieve roster 2 [(12,4,14),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1776
theorem T6_516 : sieve roster 2 [(12,4,15),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1777
theorem T6_517 : sieve roster 2 [(12,8,20),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1778
  · exact T7_1779
theorem T6_518 : sieve roster 2 [(12,12,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1780
  · exact T7_1781
  · exact T7_1782
  · exact T7_1783
theorem T6_520 : sieve roster 2 [(16,4,20),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1785
  · exact T7_1786
theorem T6_521 : sieve roster 2 [(16,8,24),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1787
  · exact T7_1788
  · exact T7_1789
  · exact T7_1790
theorem T6_522 : sieve roster 2 [(16,12,28),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28}) (ds:=[0,1,2,4,8,12,16,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,15),(16,12,17),(16,12,18),(16,12,19),(16,12,20),(16,12,21),(16,12,22),(16,12,23),(16,12,24),(16,12,25),(16,12,26),(16,12,27),(16,16,32),(28,8,36),(28,12,40),(28,16,44),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1791
  · exact T7_1792
  · exact T7_1793
  · exact T7_1794
  · exact T7_1795
  · exact T7_1796
  · exact T7_1797
  · exact T7_1798
  · exact T7_1799
  · exact T7_1800
  · exact T7_1801
  · exact T7_1802
  · exact T7_1803
  · exact T7_1804
  · exact T7_1805
  · exact T7_1806
  · exact T7_1807
theorem T6_523 : sieve roster 2 [(16,16,32),(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(16,8,24),(16,12,28),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,4,36),(32,8,40),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1808
  · exact T7_1809
  · exact T7_1810
  · exact T7_1811
  · exact T7_1812
  · exact T7_1813
  · exact T7_1814
  · exact T7_1815
  · exact T7_1816
  · exact T7_1817
  · exact T7_1818
  · exact T7_1819
  · exact T7_1820
  · exact T7_1821
  · exact T7_1822
  · exact T7_1823
  · exact T7_1824
  · exact T7_1825
  · exact T7_1826
theorem T5_129 : sieve roster 3 [(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16}) (ds:=[0,1,2,4,8,12,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,11),(8,8,13),(8,8,14),(8,8,15),(12,4,11),(12,4,13),(12,4,14),(12,4,15),(12,8,20),(12,12,24),(16,2,18),(16,4,20),(16,8,24),(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_509
  · exact T6_510
  · exact T6_511
  · exact T6_512
  · exact T6_513
  · exact T6_514
  · exact T6_515
  · exact T6_516
  · exact T6_517
  · exact T6_518
  · exact T6_519
  · exact T6_520
  · exact T6_521
  · exact T6_522
  · exact T6_523
theorem row5_129 : sieve roster 3 [(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_129
end GP129
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP139
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12,16} 12 4 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,16} 12 4 11).trans (by decide +kernel)
theorem C1 : cash [(12,4,11),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C0 F0
theorem T6_593 : sieve roster 2 [(12,4,11),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,8,12,16} 12 4 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,16} 12 4 13).trans (by decide +kernel)
theorem C2 : cash [(12,4,13),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C0 F1
theorem T6_594 : sieve roster 2 [(12,4,13),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,8,12,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(16,2,18),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C0 F2
theorem T6_599 : sieve roster 2 [(16,2,18),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,8,12,16,28} 16 12 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 15).trans (by decide +kernel)
theorem C5 : cash [(16,12,15),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F3
theorem T7_2206 : sieve roster 1 [(16,12,15),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,12,16,28} 16 12 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 17).trans (by decide +kernel)
theorem C6 : cash [(16,12,17),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F4
theorem T7_2207 : sieve roster 1 [(16,12,17),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,12,16,28} 16 12 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 18).trans (by decide +kernel)
theorem C7 : cash [(16,12,18),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F5
theorem T7_2208 : sieve roster 1 [(16,12,18),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,12,16,28} 16 12 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 19).trans (by decide +kernel)
theorem C8 : cash [(16,12,19),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F6
theorem T7_2209 : sieve roster 1 [(16,12,19),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,12,16,28} 16 12 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 20).trans (by decide +kernel)
theorem C9 : cash [(16,12,20),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F7
theorem T7_2210 : sieve roster 1 [(16,12,20),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,12,16,28} 16 12 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 21).trans (by decide +kernel)
theorem C10 : cash [(16,12,21),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F8
theorem T7_2211 : sieve roster 1 [(16,12,21),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,16,28} 16 12 22 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 22).trans (by decide +kernel)
theorem C11 : cash [(16,12,22),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F9
theorem T7_2212 : sieve roster 1 [(16,12,22),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,16,28} 16 12 23 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 23).trans (by decide +kernel)
theorem C12 : cash [(16,12,23),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C4 F10
theorem T7_2213 : sieve roster 1 [(16,12,23),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem B0 : gpK [(16,12,25),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 25 [(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2215 : sieve roster 1 [(16,12,25),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(16,12,26),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 26 [(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2216 : sieve roster 1 [(16,12,26),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(16,12,27),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 27 [(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2217 : sieve roster 1 [(16,12,27),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem C13 : cash [(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F11 : fee56 {0,1,2,4,8,12,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 14).trans (by decide +kernel)
theorem C14 : cash [(16,16,14),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F11
theorem T7_2226 : sieve roster 1 [(16,16,14),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 15).trans (by decide +kernel)
theorem C15 : cash [(16,16,15),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F12
theorem T7_2227 : sieve roster 1 [(16,16,15),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,12,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 17).trans (by decide +kernel)
theorem C16 : cash [(16,16,17),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F13
theorem T7_2228 : sieve roster 1 [(16,16,17),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,12,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 18).trans (by decide +kernel)
theorem C17 : cash [(16,16,18),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F14
theorem T7_2229 : sieve roster 1 [(16,16,18),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,12,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 19).trans (by decide +kernel)
theorem C18 : cash [(16,16,19),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C13 F15
theorem T7_2230 : sieve roster 1 [(16,16,19),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem L8_683 : sieve roster 0 [(28,28,56),(16,12,24),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_687 : sieve roster 0 [(28,28,56),(28,16,44),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_688 : sieve roster 0 [(28,16,44),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_689 : sieve roster 0 [(28,28,18),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_690 : sieve roster 0 [(28,28,19),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_691 : sieve roster 0 [(28,28,20),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_692 : sieve roster 0 [(28,28,21),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_693 : sieve roster 0 [(28,28,22),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_694 : sieve roster 0 [(28,28,23),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_695 : sieve roster 0 [(28,28,24),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_696 : sieve roster 0 [(28,28,25),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_697 : sieve roster 0 [(28,28,26),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_698 : sieve roster 0 [(28,28,27),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_699 : sieve roster 0 [(28,28,29),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_700 : sieve roster 0 [(28,28,30),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_701 : sieve roster 0 [(28,28,31),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_702 : sieve roster 0 [(28,28,32),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_703 : sieve roster 0 [(28,28,36),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_704 : sieve roster 0 [(28,28,40),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_705 : sieve roster 0 [(28,28,44),(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_706 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_707 : sieve roster 0 [(28,28,56),(16,16,28),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem T7_2185 : sieve roster 1 [(16,16,32),(8,8,11),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16,32}) (ds:=[0,1,2,4,8,11,12,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2186 : sieve roster 1 [(16,16,32),(8,8,13),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16,32}) (ds:=[0,1,2,4,8,12,13,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2187 : sieve roster 1 [(16,16,32),(8,8,14),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2188 : sieve roster 1 [(16,16,32),(8,8,15),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2191 : sieve roster 1 [(16,16,32),(12,4,14),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2192 : sieve roster 1 [(16,16,32),(12,4,15),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2193 : sieve roster 1 [(20,16,36),(12,8,20),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2194 : sieve roster 1 [(20,20,40),(12,8,20),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2195 : sieve roster 1 [(16,16,32),(12,12,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2196 : sieve roster 1 [(24,12,36),(12,12,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2197 : sieve roster 1 [(24,16,40),(12,12,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2198 : sieve roster 1 [(24,24,48),(12,12,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2200 : sieve roster 1 [(20,16,36),(16,4,20),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2201 : sieve roster 1 [(20,20,40),(16,4,20),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2202 : sieve roster 1 [(16,16,32),(16,8,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2203 : sieve roster 1 [(24,12,36),(16,8,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2204 : sieve roster 1 [(24,16,40),(16,8,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2205 : sieve roster 1 [(24,24,48),(16,8,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2214 : sieve roster 1 [(16,12,24),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,28}) (ds:=[0,1,2,4,8,12,16,24,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_683
theorem T7_2218 : sieve roster 1 [(16,16,32),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2219 : sieve roster 1 [(28,8,36),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,36}) (ds:=[0,1,2,4,8,12,16,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2220 : sieve roster 1 [(28,12,40),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,40}) (ds:=[0,1,2,4,8,12,16,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2221 : sieve roster 1 [(28,16,44),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,44}) (ds:=[0,1,2,4,8,12,16,28,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_687
theorem T7_2222 : sieve roster 1 [(28,28,56),(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,56}) (ds:=[0,1,2,4,8,12,16,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,16,44),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,36),(28,28,40),(28,28,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_688
  · exact L8_689
  · exact L8_690
  · exact L8_691
  · exact L8_692
  · exact L8_693
  · exact L8_694
  · exact L8_695
  · exact L8_696
  · exact L8_697
  · exact L8_698
  · exact L8_699
  · exact L8_700
  · exact L8_701
  · exact L8_702
  · exact L8_703
  · exact L8_704
  · exact L8_705
theorem T7_2223 : sieve roster 1 [(12,12,24),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2224 : sieve roster 1 [(16,8,24),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2225 : sieve roster 1 [(16,12,28),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2231 : sieve roster 1 [(16,16,20),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,32}) (ds:=[0,1,2,4,8,12,16,20,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2232 : sieve roster 1 [(16,16,21),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,21,32}) (ds:=[0,1,2,4,8,12,16,21,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2233 : sieve roster 1 [(16,16,22),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,22,32}) (ds:=[0,1,2,4,8,12,16,22,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2234 : sieve roster 1 [(16,16,23),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,23,32}) (ds:=[0,1,2,4,8,12,16,23,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2235 : sieve roster 1 [(16,16,24),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_706
theorem T7_2236 : sieve roster 1 [(16,16,28),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_707
theorem T7_2237 : sieve roster 1 [(32,4,36),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,36}) (ds:=[0,1,2,4,8,12,16,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2238 : sieve roster 1 [(32,8,40),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,40}) (ds:=[0,1,2,4,8,12,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2239 : sieve roster 1 [(32,12,44),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,44}) (ds:=[0,1,2,4,8,12,16,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2240 : sieve roster 1 [(32,16,48),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2241 : sieve roster 1 [(32,32,64),(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_589 : sieve roster 2 [(8,8,11),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16}) (ds:=[0,1,2,4,8,11,12,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2185
theorem T6_590 : sieve roster 2 [(8,8,13),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16}) (ds:=[0,1,2,4,8,12,13,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2186
theorem T6_591 : sieve roster 2 [(8,8,14),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2187
theorem T6_592 : sieve roster 2 [(8,8,15),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2188
theorem T6_595 : sieve roster 2 [(12,4,14),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2191
theorem T6_596 : sieve roster 2 [(12,4,15),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2192
theorem T6_597 : sieve roster 2 [(12,8,20),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2193
  · exact T7_2194
theorem T6_598 : sieve roster 2 [(12,12,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2195
  · exact T7_2196
  · exact T7_2197
  · exact T7_2198
theorem T6_600 : sieve roster 2 [(16,4,20),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2200
  · exact T7_2201
theorem T6_601 : sieve roster 2 [(16,8,24),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2202
  · exact T7_2203
  · exact T7_2204
  · exact T7_2205
theorem T6_602 : sieve roster 2 [(16,12,28),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28}) (ds:=[0,1,2,4,8,12,16,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,15),(16,12,17),(16,12,18),(16,12,19),(16,12,20),(16,12,21),(16,12,22),(16,12,23),(16,12,24),(16,12,25),(16,12,26),(16,12,27),(16,16,32),(28,8,36),(28,12,40),(28,16,44),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2206
  · exact T7_2207
  · exact T7_2208
  · exact T7_2209
  · exact T7_2210
  · exact T7_2211
  · exact T7_2212
  · exact T7_2213
  · exact T7_2214
  · exact T7_2215
  · exact T7_2216
  · exact T7_2217
  · exact T7_2218
  · exact T7_2219
  · exact T7_2220
  · exact T7_2221
  · exact T7_2222
theorem T6_603 : sieve roster 2 [(16,16,32),(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(16,8,24),(16,12,28),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,4,36),(32,8,40),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2223
  · exact T7_2224
  · exact T7_2225
  · exact T7_2226
  · exact T7_2227
  · exact T7_2228
  · exact T7_2229
  · exact T7_2230
  · exact T7_2231
  · exact T7_2232
  · exact T7_2233
  · exact T7_2234
  · exact T7_2235
  · exact T7_2236
  · exact T7_2237
  · exact T7_2238
  · exact T7_2239
  · exact T7_2240
  · exact T7_2241
theorem T5_139 : sieve roster 3 [(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16}) (ds:=[0,1,2,4,8,12,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,11),(8,8,13),(8,8,14),(8,8,15),(12,4,11),(12,4,13),(12,4,14),(12,4,15),(12,8,20),(12,12,24),(16,2,18),(16,4,20),(16,8,24),(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_589
  · exact T6_590
  · exact T6_591
  · exact T6_592
  · exact T6_593
  · exact T6_594
  · exact T6_595
  · exact T6_596
  · exact T6_597
  · exact T6_598
  · exact T6_599
  · exact T6_600
  · exact T6_601
  · exact T6_602
  · exact T6_603
theorem row5_139 : sieve roster 3 [(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_139
end GP139
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP114
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10} 10 8 18).trans (by decide +kernel)
theorem C2 : cash [(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,10,18} 8 8 16 ≤ 6 := (cost_basic {0,1,2,4,8,10,18} 8 8 16).trans (by decide +kernel)
theorem C3 : cash [(8,8,16),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F2
theorem T6_423 : sieve roster 2 [(8,8,16),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10,18} 10 4 14 ≤ 6 := (cost_basic {0,1,2,4,8,10,18} 10 4 14).trans (by decide +kernel)
theorem C4 : cash [(10,4,14),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F3
theorem T6_424 : sieve roster 2 [(10,4,14),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,4,8,10,18} 10 8 12 ≤ 5 := (cost_forced {0,1,2,4,8,10,18} 10 8 12).trans (by decide +kernel)
theorem C6 : cash [(10,8,12),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C5 F4
theorem T6_425 : sieve roster 2 [(10,8,12),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,10,18} 10 8 13 ≤ 5 := (cost_forced {0,1,2,4,8,10,18} 10 8 13).trans (by decide +kernel)
theorem C7 : cash [(10,8,13),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C5 F5
theorem T6_426 : sieve roster 2 [(10,8,13),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,10,18} 10 8 14 ≤ 6 := (cost_forced {0,1,2,4,8,10,18} 10 8 14).trans (by decide +kernel)
theorem C8 : cash [(10,8,14),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F6
theorem T6_427 : sieve roster 2 [(10,8,14),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,10,18} 10 8 15 ≤ 6 := (cost_forced {0,1,2,4,8,10,18} 10 8 15).trans (by decide +kernel)
theorem C9 : cash [(10,8,15),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F7
theorem T6_428 : sieve roster 2 [(10,8,15),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem B0 : gpK [(10,8,17),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 10 8 17 [(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_430 : sieve roster 2 [(10,8,17),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem F8 : fee56 {0,1,2,4,8,10,18} 18 2 20 ≤ 5 := (cost_cut {0,1,2,4,8,10,18} 18 2 20 4 (by decide +kernel)).trans (by decide +kernel)
theorem C10 : cash [(18,2,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C5 F8
theorem T6_432 : sieve roster 2 [(18,2,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,10,18} 10 8 16 ≤ 7 := (cost_basic {0,1,2,4,8,10,18} 10 8 16).trans (by decide +kernel)
theorem C11 : cash [(10,8,16),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F9
theorem F10 : fee56 {0,1,2,4,8,10,16,18} 18 16 34 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,18} 18 16 34).trans (by decide +kernel)
theorem C12 : cash [(18,16,34),(10,8,16),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,18}) (by decide +kernel) C11 F10
theorem T7_1473 : sieve roster 1 [(18,16,34),(10,8,16),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,10,18} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,18} 10 10 20).trans (by decide +kernel)
theorem C13 : cash [(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F11
theorem F12 : fee56 {0,1,2,4,8,10,18,20} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,10,18,20} 18 18 36).trans (by decide +kernel)
theorem C14 : cash [(18,18,36),(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C13 F12
theorem T7_1477 : sieve roster 1 [(18,18,36),(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,10,18,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,8,10,18,20} 20 10 30).trans (by decide +kernel)
theorem C15 : cash [(20,10,30),(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C13 F13
theorem T7_1478 : sieve roster 1 [(20,10,30),(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,10,18} 18 4 22 ≤ 7 := (cost_basic {0,1,2,4,8,10,18} 18 4 22).trans (by decide +kernel)
theorem C16 : cash [(18,4,22),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F14
theorem F15 : fee56 {0,1,2,4,8,10,18,22} 22 18 40 ≤ 11 := (cost_basic {0,1,2,4,8,10,18,22} 22 18 40).trans (by decide +kernel)
theorem C17 : cash [(22,18,40),(18,4,22),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,22}) (by decide +kernel) C16 F15
theorem T7_1482 : sieve roster 1 [(22,18,40),(18,4,22),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,10,18} 18 8 26 ≤ 8 := (cost_basic {0,1,2,4,8,10,18} 18 8 26).trans (by decide +kernel)
theorem C18 : cash [(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F16
theorem F17 : fee56 {0,1,2,4,8,10,18,26} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,10,18,26} 18 18 36).trans (by decide +kernel)
theorem C19 : cash [(18,18,36),(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,26}) (by decide +kernel) C18 F17
theorem T7_1484 : sieve roster 1 [(18,18,36),(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,10,18,26} 26 10 36 ≤ 10 := (cost_basic {0,1,2,4,8,10,18,26} 26 10 36).trans (by decide +kernel)
theorem C20 : cash [(26,10,36),(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,26}) (by decide +kernel) C18 F18
theorem T7_1485 : sieve roster 1 [(26,10,36),(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem C21 : cash [(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F19 : fee56 {0,1,2,4,8,10,18,28} 18 10 15 ≤ 5 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 15).trans (by decide +kernel)
theorem C22 : cash [(18,10,15),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F19
theorem T7_1488 : sieve roster 1 [(18,10,15),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,10,18,28} 18 10 16 ≤ 5 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 16).trans (by decide +kernel)
theorem C23 : cash [(18,10,16),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F20
theorem T7_1489 : sieve roster 1 [(18,10,16),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,10,18,28} 18 10 17 ≤ 5 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 17).trans (by decide +kernel)
theorem C24 : cash [(18,10,17),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F21
theorem T7_1490 : sieve roster 1 [(18,10,17),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,10,18,28} 18 10 19 ≤ 6 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 19).trans (by decide +kernel)
theorem C25 : cash [(18,10,19),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F22
theorem T7_1491 : sieve roster 1 [(18,10,19),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,10,18,28} 18 10 20 ≤ 7 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 20).trans (by decide +kernel)
theorem C26 : cash [(18,10,20),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F23
theorem T7_1492 : sieve roster 1 [(18,10,20),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,10,18,28} 18 10 21 ≤ 7 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 21).trans (by decide +kernel)
theorem C27 : cash [(18,10,21),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F24
theorem T7_1493 : sieve roster 1 [(18,10,21),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,10,18,28} 18 10 22 ≤ 8 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 22).trans (by decide +kernel)
theorem C28 : cash [(18,10,22),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F25
theorem T7_1494 : sieve roster 1 [(18,10,22),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,10,18,28} 18 10 23 ≤ 8 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 23).trans (by decide +kernel)
theorem C29 : cash [(18,10,23),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F26
theorem T7_1495 : sieve roster 1 [(18,10,23),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,10,18,28} 18 10 24 ≤ 8 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 24).trans (by decide +kernel)
theorem C30 : cash [(18,10,24),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F27
theorem T7_1496 : sieve roster 1 [(18,10,24),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,10,18,28} 18 10 25 ≤ 8 := (cost_forced {0,1,2,4,8,10,18,28} 18 10 25).trans (by decide +kernel)
theorem C31 : cash [(18,10,25),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C21 F28
theorem T7_1497 : sieve roster 1 [(18,10,25),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,10,18} 18 10 28 ≤ 9 := (cost_basic {0,1,2,4,8,10,18} 18 10 28).trans (by decide +kernel)
theorem C32 : cash [(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F29
theorem F30 : fee56 {0,1,2,4,8,10,18,28} 18 10 26 ≤ 9 := (cost_basic {0,1,2,4,8,10,18,28} 18 10 26).trans (by decide +kernel)
theorem C33 : cash [(18,10,26),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C32 F30
theorem T7_1498 : sieve roster 1 [(18,10,26),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,8,10,18,28} 18 10 27 ≤ 9 := (cost_basic {0,1,2,4,8,10,18,28} 18 10 27).trans (by decide +kernel)
theorem C34 : cash [(18,10,27),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C32 F31
theorem T7_1499 : sieve roster 1 [(18,10,27),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,10,18,28} 28 8 36 ≤ 9 := (cost_basic {0,1,2,4,8,10,18,28} 28 8 36).trans (by decide +kernel)
theorem C35 : cash [(28,8,36),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,28}) (by decide +kernel) C32 F32
theorem T7_1501 : sieve roster 1 [(28,8,36),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,10,18} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,10,18} 18 18 36).trans (by decide +kernel)
theorem C36 : cash [(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,10,18}) (by decide +kernel) C2 F33
theorem F34 : fee56 {0,1,2,4,8,10,18,36} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,18,36} 10 10 20).trans (by decide +kernel)
theorem C37 : cash [(10,10,20),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C36 F34
theorem T7_1505 : sieve roster 1 [(10,10,20),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,10,18,36} 18 8 26 ≤ 8 := (cost_basic {0,1,2,4,8,10,18,36} 18 8 26).trans (by decide +kernel)
theorem C38 : cash [(18,8,26),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C36 F35
theorem T7_1506 : sieve roster 1 [(18,8,26),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem C39 : cash [(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F36 : fee56 {0,1,2,4,8,10,18,36} 18 18 14 ≤ 5 := (cost_forced {0,1,2,4,8,10,18,36} 18 18 14).trans (by decide +kernel)
theorem C40 : cash [(18,18,14),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C39 F36
theorem T7_1508 : sieve roster 1 [(18,18,14),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,10,18,36} 18 18 15 ≤ 5 := (cost_forced {0,1,2,4,8,10,18,36} 18 18 15).trans (by decide +kernel)
theorem C41 : cash [(18,18,15),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C39 F37
theorem T7_1509 : sieve roster 1 [(18,18,15),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,8,10,18,36} 18 18 16 ≤ 5 := (cost_forced {0,1,2,4,8,10,18,36} 18 18 16).trans (by decide +kernel)
theorem C42 : cash [(18,18,16),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C39 F38
theorem T7_1510 : sieve roster 1 [(18,18,16),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,8,10,18,36} 18 18 17 ≤ 5 := (cost_forced {0,1,2,4,8,10,18,36} 18 18 17).trans (by decide +kernel)
theorem C43 : cash [(18,18,17),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C39 F39
theorem T7_1511 : sieve roster 1 [(18,18,17),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,8,10,18,36} 18 18 19 ≤ 6 := (cost_forced {0,1,2,4,8,10,18,36} 18 18 19).trans (by decide +kernel)
theorem C44 : cash [(18,18,19),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C39 F40
theorem T7_1512 : sieve roster 1 [(18,18,19),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,8,10,18,36} 18 18 20 ≤ 7 := (cost_forced {0,1,2,4,8,10,18,36} 18 18 20).trans (by decide +kernel)
theorem C45 : cash [(18,18,20),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C39 F41
theorem T7_1513 : sieve roster 1 [(18,18,20),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,4,8,10,18,36} 18 18 22 ≤ 8 := (cost_forced {0,1,2,4,8,10,18,36} 18 18 22).trans (by decide +kernel)
theorem C46 : cash [(18,18,22),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C36 F42
theorem T7_1514 : sieve roster 1 [(18,18,22),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,8,10,18,36} 36 4 40 ≤ 8 := (cost_basic {0,1,2,4,8,10,18,36} 36 4 40).trans (by decide +kernel)
theorem C47 : cash [(36,4,40),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C36 F43
theorem T7_1517 : sieve roster 1 [(36,4,40),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem L8_365 : sieve roster 0 [(28,28,56),(28,18,46),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_366 : sieve roster 0 [(28,18,46),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_367 : sieve roster 0 [(28,28,17),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_368 : sieve roster 0 [(28,28,19),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_369 : sieve roster 0 [(28,28,20),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_370 : sieve roster 0 [(28,28,21),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_371 : sieve roster 0 [(28,28,22),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_372 : sieve roster 0 [(28,28,23),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_373 : sieve roster 0 [(28,28,24),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_374 : sieve roster 0 [(28,28,25),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_375 : sieve roster 0 [(28,28,26),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_376 : sieve roster 0 [(28,28,27),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_377 : sieve roster 0 [(28,28,29),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_378 : sieve roster 0 [(28,28,30),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_379 : sieve roster 0 [(28,28,31),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_380 : sieve roster 0 [(28,28,32),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_381 : sieve roster 0 [(28,28,33),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_382 : sieve roster 0 [(28,28,34),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_383 : sieve roster 0 [(28,28,35),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_384 : sieve roster 0 [(28,28,36),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_385 : sieve roster 0 [(28,28,38),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_386 : sieve roster 0 [(28,28,46),(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F44 : fee56 {0,1,2,4,8,10,18,36} 18 18 28 ≤ 10 := (cost_basic {0,1,2,4,8,10,18,36} 18 18 28).trans (by decide +kernel)
theorem C48 : cash [(18,18,28),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,10,18,36}) (by decide +kernel) C36 F44
theorem F45 : fee56 {0,1,2,4,8,10,18,28,36} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,8,10,18,28,36} 28 28 56).trans (by decide +kernel)
theorem C49 : cash [(28,28,56),(18,18,28),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,18,28,36}) (by decide +kernel) C48 F45
theorem L8_388 : sieve roster 0 [(28,28,56),(18,18,28),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C49 (by decide +kernel)
theorem T7_1474 : sieve roster 1 [(18,18,36),(10,8,16),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,18,36}) (ds:=[0,1,2,4,8,10,16,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1479 : sieve roster 1 [(20,18,38),(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,38}) (ds:=[0,1,2,4,8,10,18,20,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1480 : sieve roster 1 [(20,20,40),(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,40}) (ds:=[0,1,2,4,8,10,18,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1483 : sieve roster 1 [(22,22,44),(18,4,22),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,22,44}) (ds:=[0,1,2,4,8,10,18,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1486 : sieve roster 1 [(26,18,44),(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,26,44}) (ds:=[0,1,2,4,8,10,18,26,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1487 : sieve roster 1 [(26,26,52),(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,26,52}) (ds:=[0,1,2,4,8,10,18,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1500 : sieve roster 1 [(18,18,36),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,28,36}) (ds:=[0,1,2,4,8,10,18,28,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1502 : sieve roster 1 [(28,10,38),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,28,38}) (ds:=[0,1,2,4,8,10,18,28,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1503 : sieve roster 1 [(28,18,46),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,28,46}) (ds:=[0,1,2,4,8,10,18,28,46]) (mx:=46) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_365
theorem T7_1504 : sieve roster 1 [(28,28,56),(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,28,56}) (ds:=[0,1,2,4,8,10,18,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,18,46),(28,28,17),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,38),(28,28,46)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_366
  · exact L8_367
  · exact L8_368
  · exact L8_369
  · exact L8_370
  · exact L8_371
  · exact L8_372
  · exact L8_373
  · exact L8_374
  · exact L8_375
  · exact L8_376
  · exact L8_377
  · exact L8_378
  · exact L8_379
  · exact L8_380
  · exact L8_381
  · exact L8_382
  · exact L8_383
  · exact L8_384
  · exact L8_385
  · exact L8_386
theorem T7_1507 : sieve roster 1 [(18,10,28),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,28,36}) (ds:=[0,1,2,4,8,10,18,28,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1515 : sieve roster 1 [(18,18,26),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,26,36}) (ds:=[0,1,2,4,8,10,18,26,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1516 : sieve roster 1 [(18,18,28),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,28,36}) (ds:=[0,1,2,4,8,10,18,28,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_388
theorem T7_1518 : sieve roster 1 [(36,8,44),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,36,44}) (ds:=[0,1,2,4,8,10,18,36,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1519 : sieve roster 1 [(36,10,46),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,36,46}) (ds:=[0,1,2,4,8,10,18,36,46]) (mx:=46) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1520 : sieve roster 1 [(36,18,54),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,36,54}) (ds:=[0,1,2,4,8,10,18,36,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1521 : sieve roster 1 [(36,36,72),(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,36,72}) (ds:=[0,1,2,4,8,10,18,36,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_429 : sieve roster 2 [(10,8,16),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,18}) (ds:=[0,1,2,4,8,10,16,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1473
  · exact T7_1474
theorem T6_431 : sieve roster 2 [(10,10,20),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20}) (ds:=[0,1,2,4,8,10,18,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(20,10,30),(20,18,38),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1477
  · exact T7_1478
  · exact T7_1479
  · exact T7_1480
theorem T6_433 : sieve roster 2 [(18,4,22),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,22}) (ds:=[0,1,2,4,8,10,18,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,18,40),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1482
  · exact T7_1483
theorem T6_434 : sieve roster 2 [(18,8,26),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,26}) (ds:=[0,1,2,4,8,10,18,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(26,10,36),(26,18,44),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1484
  · exact T7_1485
  · exact T7_1486
  · exact T7_1487
theorem T6_435 : sieve roster 2 [(18,10,28),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,28}) (ds:=[0,1,2,4,8,10,18,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,10,15),(18,10,16),(18,10,17),(18,10,19),(18,10,20),(18,10,21),(18,10,22),(18,10,23),(18,10,24),(18,10,25),(18,10,26),(18,10,27),(18,18,36),(28,8,36),(28,10,38),(28,18,46),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1488
  · exact T7_1489
  · exact T7_1490
  · exact T7_1491
  · exact T7_1492
  · exact T7_1493
  · exact T7_1494
  · exact T7_1495
  · exact T7_1496
  · exact T7_1497
  · exact T7_1498
  · exact T7_1499
  · exact T7_1500
  · exact T7_1501
  · exact T7_1502
  · exact T7_1503
  · exact T7_1504
theorem T6_436 : sieve roster 2 [(18,18,36),(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,36}) (ds:=[0,1,2,4,8,10,18,36]) (mx:=36) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(18,8,26),(18,10,28),(18,18,14),(18,18,15),(18,18,16),(18,18,17),(18,18,19),(18,18,20),(18,18,22),(18,18,26),(18,18,28),(36,4,40),(36,8,44),(36,10,46),(36,18,54),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1505
  · exact T7_1506
  · exact T7_1507
  · exact T7_1508
  · exact T7_1509
  · exact T7_1510
  · exact T7_1511
  · exact T7_1512
  · exact T7_1513
  · exact T7_1514
  · exact T7_1515
  · exact T7_1516
  · exact T7_1517
  · exact T7_1518
  · exact T7_1519
  · exact T7_1520
  · exact T7_1521
theorem T5_114 : sieve roster 3 [(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18}) (ds:=[0,1,2,4,8,10,18]) (mx:=18) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16),(10,4,14),(10,8,12),(10,8,13),(10,8,14),(10,8,15),(10,8,16),(10,8,17),(10,10,20),(18,2,20),(18,4,22),(18,8,26),(18,10,28),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_423
  · exact T6_424
  · exact T6_425
  · exact T6_426
  · exact T6_427
  · exact T6_428
  · exact T6_429
  · exact T6_430
  · exact T6_431
  · exact T6_432
  · exact T6_433
  · exact T6_434
  · exact T6_435
  · exact T6_436
theorem row5_114 : sieve roster 3 [(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_114
end GP114
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_126 : sieve roster 3 [(8,8,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP126.row5_126
theorem row5_129 : sieve roster 3 [(12,4,16),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP129.row5_129
theorem row5_139 : sieve roster 3 [(8,4,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP139.row5_139
theorem row5_114 : sieve roster 3 [(10,8,18),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := GP114.row5_114
#print axioms row5_114
end MF25.ChapterSix.Table56
end
