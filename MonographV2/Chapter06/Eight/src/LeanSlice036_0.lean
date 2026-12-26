import QuickCut
import Deficit
namespace MF25.ChapterSix.Table56
namespace GP130
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12,20} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,8,12,20} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(12,2,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F0
theorem T6_527 : sieve roster 2 [(12,2,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,8,12,20} 12 8 10 ≤ 4 := (cost_forced {0,1,2,4,8,12,20} 12 8 10).trans (by decide +kernel)
theorem C2 : cash [(12,8,10),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F1
theorem T6_529 : sieve roster 2 [(12,8,10),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,20} 12 8 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,20} 12 8 11).trans (by decide +kernel)
theorem C3 : cash [(12,8,11),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F2
theorem T6_530 : sieve roster 2 [(12,8,11),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem B0 : gpK [(12,8,17),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 8 17 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_535 : sieve roster 2 [(12,8,17),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem B1 : gpK [(12,8,18),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 8 18 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_536 : sieve roster 2 [(12,8,18),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B1
theorem B2 : gpK [(12,8,19),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 8 19 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_537 : sieve roster 2 [(12,8,19),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B2
theorem F3 : fee56 {0,1,2,4,8,12,20} 20 1 21 ≤ 4 := (cost_cut {0,1,2,4,8,12,20} 20 1 21 2 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(20,1,21),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F3
theorem T6_539 : sieve roster 2 [(20,1,21),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,12,20} 12 8 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,20} 12 8 13).trans (by decide +kernel)
theorem C5 : cash [(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F4
theorem F5 : fee56 {0,1,2,4,8,12,13,20} 20 12 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,13,20} 20 12 32).trans (by decide +kernel)
theorem C6 : cash [(20,12,32),(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,13,20}) (by decide +kernel) C5 F5
theorem T7_1837 : sieve roster 1 [(20,12,32),(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,12,13,20} 20 13 33 ≤ 11 := (cost_basic {0,1,2,4,8,12,13,20} 20 13 33).trans (by decide +kernel)
theorem C7 : cash [(20,13,33),(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,13,20}) (by decide +kernel) C5 F6
theorem T7_1838 : sieve roster 1 [(20,13,33),(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,12,20} 12 8 14 ≤ 6 := (cost_forced {0,1,2,4,8,12,20} 12 8 14).trans (by decide +kernel)
theorem C8 : cash [(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F7
theorem F8 : fee56 {0,1,2,4,8,12,14,20} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,8,12,14,20} 14 14 28).trans (by decide +kernel)
theorem C9 : cash [(14,14,28),(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,20}) (by decide +kernel) C8 F8
theorem T7_1840 : sieve roster 1 [(14,14,28),(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,14,20} 20 12 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,14,20} 20 12 32).trans (by decide +kernel)
theorem C10 : cash [(20,12,32),(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,20}) (by decide +kernel) C8 F9
theorem T7_1841 : sieve roster 1 [(20,12,32),(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,20} 12 8 15 ≤ 6 := (cost_forced {0,1,2,4,8,12,20} 12 8 15).trans (by decide +kernel)
theorem C11 : cash [(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F10
theorem F11 : fee56 {0,1,2,4,8,12,15,20} 15 15 30 ≤ 10 := (cost_basic {0,1,2,4,8,12,15,20} 15 15 30).trans (by decide +kernel)
theorem C12 : cash [(15,15,30),(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,15,20}) (by decide +kernel) C11 F11
theorem T7_1844 : sieve roster 1 [(15,15,30),(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,15,20} 20 12 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,15,20} 20 12 32).trans (by decide +kernel)
theorem C13 : cash [(20,12,32),(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,15,20}) (by decide +kernel) C11 F12
theorem T7_1845 : sieve roster 1 [(20,12,32),(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,12,20} 20 2 22 ≤ 5 := (cost_cut {0,1,2,4,8,12,20} 20 2 22 4 (by decide +kernel)).trans (by decide +kernel)
theorem C14 : cash [(20,2,22),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,20}) (by decide +kernel) C0 F13
theorem F14 : fee56 {0,1,2,4,8,12,20,22} 22 20 42 ≤ 11 := (cost_basic {0,1,2,4,8,12,20,22} 22 20 42).trans (by decide +kernel)
theorem C15 : cash [(22,20,42),(20,2,22),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,20,22}) (by decide +kernel) C14 F14
theorem T7_1871 : sieve roster 1 [(22,20,42),(20,2,22),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem C16 : cash [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F15 : fee56 {0,1,2,4,8,12,20,32} 20 12 14 ≤ 4 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 14).trans (by decide +kernel)
theorem C17 : cash [(20,12,14),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F15
theorem T7_1885 : sieve roster 1 [(20,12,14),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,12,20,32} 20 12 15 ≤ 4 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 15).trans (by decide +kernel)
theorem C18 : cash [(20,12,15),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F16
theorem T7_1886 : sieve roster 1 [(20,12,15),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,12,20,32} 20 12 16 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 16).trans (by decide +kernel)
theorem C19 : cash [(20,12,16),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F17
theorem T7_1887 : sieve roster 1 [(20,12,16),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,12,20,32} 20 12 17 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 17).trans (by decide +kernel)
theorem C20 : cash [(20,12,17),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F18
theorem T7_1888 : sieve roster 1 [(20,12,17),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,12,20,32} 20 12 18 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 18).trans (by decide +kernel)
theorem C21 : cash [(20,12,18),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F19
theorem T7_1889 : sieve roster 1 [(20,12,18),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,12,20,32} 20 12 19 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 19).trans (by decide +kernel)
theorem C22 : cash [(20,12,19),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F20
theorem T7_1890 : sieve roster 1 [(20,12,19),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,12,20,32} 20 12 21 ≤ 6 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 21).trans (by decide +kernel)
theorem C23 : cash [(20,12,21),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F21
theorem T7_1891 : sieve roster 1 [(20,12,21),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,12,20,32} 20 12 22 ≤ 7 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 22).trans (by decide +kernel)
theorem C24 : cash [(20,12,22),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F22
theorem T7_1892 : sieve roster 1 [(20,12,22),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,12,20,32} 20 12 23 ≤ 7 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 23).trans (by decide +kernel)
theorem C25 : cash [(20,12,23),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F23
theorem T7_1893 : sieve roster 1 [(20,12,23),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem B3 : gpK [(20,12,25),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 12 25 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1895 : sieve roster 1 [(20,12,25),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem B4 : gpK [(20,12,26),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 12 26 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1896 : sieve roster 1 [(20,12,26),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem B5 : gpK [(20,12,27),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 12 27 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1897 : sieve roster 1 [(20,12,27),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem B6 : gpK [(20,12,29),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 12 29 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1899 : sieve roster 1 [(20,12,29),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem B7 : gpK [(20,12,30),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 12 30 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1900 : sieve roster 1 [(20,12,30),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B7
theorem B8 : gpK [(20,12,31),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 12 31 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1901 : sieve roster 1 [(20,12,31),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B8
theorem C26 : cash [(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F24 : fee56 {0,1,2,4,8,12,20,40} 12 8 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 12 8 13).trans (by decide +kernel)
theorem C27 : cash [(12,8,13),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F24
theorem T7_1908 : sieve roster 1 [(12,8,13),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,12,20,40} 12 8 14 ≤ 6 := (cost_forced {0,1,2,4,8,12,20,40} 12 8 14).trans (by decide +kernel)
theorem C28 : cash [(12,8,14),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F25
theorem T7_1909 : sieve roster 1 [(12,8,14),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,12,20,40} 12 8 15 ≤ 6 := (cost_forced {0,1,2,4,8,12,20,40} 12 8 15).trans (by decide +kernel)
theorem C29 : cash [(12,8,15),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F26
theorem T7_1910 : sieve roster 1 [(12,8,15),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,12,20,40} 20 20 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 13).trans (by decide +kernel)
theorem C30 : cash [(20,20,13),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F27
theorem T7_1919 : sieve roster 1 [(20,20,13),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,12,20,40} 20 20 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 14).trans (by decide +kernel)
theorem C31 : cash [(20,20,14),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F28
theorem T7_1920 : sieve roster 1 [(20,20,14),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,12,20,40} 20 20 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 15).trans (by decide +kernel)
theorem C32 : cash [(20,20,15),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F29
theorem T7_1921 : sieve roster 1 [(20,20,15),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,12,20,40} 20 20 16 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 16).trans (by decide +kernel)
theorem C33 : cash [(20,20,16),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F30
theorem T7_1922 : sieve roster 1 [(20,20,16),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,8,12,20,40} 20 20 17 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 17).trans (by decide +kernel)
theorem C34 : cash [(20,20,17),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F31
theorem T7_1923 : sieve roster 1 [(20,20,17),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,12,20,40} 20 20 18 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 18).trans (by decide +kernel)
theorem C35 : cash [(20,20,18),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F32
theorem T7_1924 : sieve roster 1 [(20,20,18),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,12,20,40} 20 20 19 ≤ 5 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 19).trans (by decide +kernel)
theorem C36 : cash [(20,20,19),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F33
theorem T7_1925 : sieve roster 1 [(20,20,19),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,12,20,40} 20 20 21 ≤ 6 := (cost_forced {0,1,2,4,8,12,20,40} 20 20 21).trans (by decide +kernel)
end GP130
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP130
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C37 : cash [(20,20,21),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F34
theorem T7_1926 : sieve roster 1 [(20,20,21),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,12,20,40} 40 2 42 ≤ 6 := (cost_cut {0,1,2,4,8,12,20,40} 40 2 42 4 (by decide +kernel)).trans (by decide +kernel)
theorem C38 : cash [(40,2,42),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,20,40}) (by decide +kernel) C26 F35
theorem T7_1932 : sieve roster 1 [(40,2,42),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem L8_528 : sieve roster 0 [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_529 : sieve roster 0 [(40,16,56),(20,20,40),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem C39 : cash [(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem L8_530 : sieve roster 0 [(28,28,56),(28,20,48),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_531 : sieve roster 0 [(28,20,48),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_532 : sieve roster 0 [(28,28,17),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_533 : sieve roster 0 [(28,28,18),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_534 : sieve roster 0 [(28,28,19),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_535 : sieve roster 0 [(28,28,21),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_536 : sieve roster 0 [(28,28,22),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_537 : sieve roster 0 [(28,28,23),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_538 : sieve roster 0 [(28,28,24),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_539 : sieve roster 0 [(28,28,25),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_540 : sieve roster 0 [(28,28,26),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_541 : sieve roster 0 [(28,28,27),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_542 : sieve roster 0 [(28,28,29),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_543 : sieve roster 0 [(28,28,30),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_544 : sieve roster 0 [(28,28,31),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_545 : sieve roster 0 [(28,28,32),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_546 : sieve roster 0 [(28,28,33),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_547 : sieve roster 0 [(28,28,34),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_548 : sieve roster 0 [(28,28,35),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_549 : sieve roster 0 [(28,28,36),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_550 : sieve roster 0 [(28,28,37),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_551 : sieve roster 0 [(28,28,38),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_552 : sieve roster 0 [(28,28,39),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_553 : sieve roster 0 [(28,28,40),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_554 : sieve roster 0 [(28,28,48),(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F36 : fee56 {0,1,2,4,8,12,20,32} 20 12 24 ≤ 8 := (cost_forced {0,1,2,4,8,12,20,32} 20 12 24).trans (by decide +kernel)
theorem C40 : cash [(20,12,24),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,20,32}) (by decide +kernel) C16 F36
theorem F37 : fee56 {0,1,2,4,8,12,20,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,20,24,32} 32 24 56).trans (by decide +kernel)
theorem C41 : cash [(32,24,56),(20,12,24),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,20,24,32}) (by decide +kernel) C40 F37
theorem L8_555 : sieve roster 0 [(32,24,56),(20,12,24),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C41 (by decide +kernel)
theorem L8_557 : sieve roster 0 [(28,28,56),(20,20,28),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_558 : sieve roster 0 [(40,20,56),(40,20,60),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1827 : sieve roster 1 [(20,20,40),(8,4,10),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20,40}) (ds:=[0,1,2,4,8,10,12,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1828 : sieve roster 1 [(20,20,40),(8,4,11),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,20,40}) (ds:=[0,1,2,4,8,11,12,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1829 : sieve roster 1 [(20,16,36),(8,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1830 : sieve roster 1 [(20,20,40),(8,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1832 : sieve roster 1 [(20,16,36),(12,4,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1833 : sieve roster 1 [(20,20,40),(12,4,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1839 : sieve roster 1 [(20,20,40),(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,20,40}) (ds:=[0,1,2,4,8,12,13,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1842 : sieve roster 1 [(20,14,34),(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,20,34}) (ds:=[0,1,2,4,8,12,14,20,34]) (mx:=34) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1843 : sieve roster 1 [(20,20,40),(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,20,40}) (ds:=[0,1,2,4,8,12,14,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1846 : sieve roster 1 [(20,15,35),(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,20,35}) (ds:=[0,1,2,4,8,12,15,20,35]) (mx:=35) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1847 : sieve roster 1 [(20,20,40),(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,20,40}) (ds:=[0,1,2,4,8,12,15,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1848 : sieve roster 1 [(16,16,32),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,32}) (ds:=[0,1,2,4,8,12,16,20,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1849 : sieve roster 1 [(20,12,32),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,32}) (ds:=[0,1,2,4,8,12,16,20,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1850 : sieve roster 1 [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_528
theorem T7_1851 : sieve roster 1 [(20,20,40),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_529
theorem T7_1864 : sieve roster 1 [(20,12,32),(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1865 : sieve roster 1 [(20,20,40),(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1866 : sieve roster 1 [(24,8,32),(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1867 : sieve roster 1 [(24,12,36),(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,36}) (ds:=[0,1,2,4,8,12,20,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1868 : sieve roster 1 [(24,20,44),(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,44}) (ds:=[0,1,2,4,8,12,20,24,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1869 : sieve roster 1 [(24,24,48),(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,48}) (ds:=[0,1,2,4,8,12,20,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1872 : sieve roster 1 [(22,22,44),(20,2,22),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,22,44}) (ds:=[0,1,2,4,8,12,20,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1873 : sieve roster 1 [(20,20,40),(20,4,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1874 : sieve roster 1 [(24,12,36),(20,4,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,36}) (ds:=[0,1,2,4,8,12,20,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1875 : sieve roster 1 [(24,20,44),(20,4,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,44}) (ds:=[0,1,2,4,8,12,20,24,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1876 : sieve roster 1 [(24,24,48),(20,4,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,48}) (ds:=[0,1,2,4,8,12,20,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1877 : sieve roster 1 [(20,12,32),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,32}) (ds:=[0,1,2,4,8,12,20,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1878 : sieve roster 1 [(20,20,40),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,40}) (ds:=[0,1,2,4,8,12,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1879 : sieve roster 1 [(28,8,36),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,36}) (ds:=[0,1,2,4,8,12,20,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1880 : sieve roster 1 [(28,12,40),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,40}) (ds:=[0,1,2,4,8,12,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1881 : sieve roster 1 [(28,20,48),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,48}) (ds:=[0,1,2,4,8,12,20,28,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_530
theorem T7_1882 : sieve roster 1 [(28,28,56),(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,56}) (ds:=[0,1,2,4,8,12,20,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,20,48),(28,28,17),(28,28,18),(28,28,19),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,37),(28,28,38),(28,28,39),(28,28,40),(28,28,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_531
  · exact L8_532
  · exact L8_533
  · exact L8_534
  · exact L8_535
  · exact L8_536
  · exact L8_537
  · exact L8_538
  · exact L8_539
  · exact L8_540
  · exact L8_541
  · exact L8_542
  · exact L8_543
  · exact L8_544
  · exact L8_545
  · exact L8_546
  · exact L8_547
  · exact L8_548
  · exact L8_549
  · exact L8_550
  · exact L8_551
  · exact L8_552
  · exact L8_553
  · exact L8_554
theorem T7_1883 : sieve roster 1 [(12,12,24),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1884 : sieve roster 1 [(20,8,28),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,32}) (ds:=[0,1,2,4,8,12,20,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1894 : sieve roster 1 [(20,12,24),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_555
end GP130
end MF25.ChapterSix.Table56
