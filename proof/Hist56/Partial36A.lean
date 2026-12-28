module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- LeanSlice036_0.lean
section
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
end

-- LeanSlice036_1.lean
section
namespace MF25.ChapterSix.Table56
namespace GP130
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_1898 : sieve roster 1 [(20,12,28),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,32}) (ds:=[0,1,2,4,8,12,20,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1902 : sieve roster 1 [(20,20,40),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1903 : sieve roster 1 [(32,4,36),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,36}) (ds:=[0,1,2,4,8,12,20,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1904 : sieve roster 1 [(32,8,40),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1905 : sieve roster 1 [(32,12,44),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,44}) (ds:=[0,1,2,4,8,12,20,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1906 : sieve roster 1 [(32,20,52),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,52}) (ds:=[0,1,2,4,8,12,20,32,52]) (mx:=52) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1907 : sieve roster 1 [(32,32,64),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,64}) (ds:=[0,1,2,4,8,12,20,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1911 : sieve roster 1 [(12,8,16),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1912 : sieve roster 1 [(12,8,17),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,17,20,40}) (ds:=[0,1,2,4,8,12,17,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1913 : sieve roster 1 [(12,8,18),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,18,20,40}) (ds:=[0,1,2,4,8,12,18,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1914 : sieve roster 1 [(12,8,19),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,19,20,40}) (ds:=[0,1,2,4,8,12,19,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1915 : sieve roster 1 [(12,12,24),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1916 : sieve roster 1 [(20,4,24),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1917 : sieve roster 1 [(20,8,28),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,40}) (ds:=[0,1,2,4,8,12,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1918 : sieve roster 1 [(20,12,32),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1927 : sieve roster 1 [(20,20,22),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,22,40}) (ds:=[0,1,2,4,8,12,20,22,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1928 : sieve roster 1 [(20,20,23),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,23,40}) (ds:=[0,1,2,4,8,12,20,23,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1929 : sieve roster 1 [(20,20,24),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1930 : sieve roster 1 [(20,20,28),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,40}) (ds:=[0,1,2,4,8,12,20,28,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_557
theorem T7_1931 : sieve roster 1 [(20,20,32),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1933 : sieve roster 1 [(40,4,44),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,44}) (ds:=[0,1,2,4,8,12,20,40,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1934 : sieve roster 1 [(40,8,48),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,48}) (ds:=[0,1,2,4,8,12,20,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1935 : sieve roster 1 [(40,12,52),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,52}) (ds:=[0,1,2,4,8,12,20,40,52]) (mx:=52) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1936 : sieve roster 1 [(40,20,60),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,60}) (ds:=[0,1,2,4,8,12,20,40,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_558
theorem T7_1937 : sieve roster 1 [(40,40,80),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,80}) (ds:=[0,1,2,4,8,12,20,40,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_524 : sieve roster 2 [(8,4,10),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20}) (ds:=[0,1,2,4,8,10,12,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1827
theorem T6_525 : sieve roster 2 [(8,4,11),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,20}) (ds:=[0,1,2,4,8,11,12,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1828
theorem T6_526 : sieve roster 2 [(8,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1829
  · exact T7_1830
theorem T6_528 : sieve roster 2 [(12,4,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1832
  · exact T7_1833
theorem T6_531 : sieve roster 2 [(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,20}) (ds:=[0,1,2,4,8,12,13,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,13,33),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1837
  · exact T7_1838
  · exact T7_1839
theorem T6_532 : sieve roster 2 [(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,20}) (ds:=[0,1,2,4,8,12,14,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(20,12,32),(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1840
  · exact T7_1841
  · exact T7_1842
  · exact T7_1843
theorem T6_533 : sieve roster 2 [(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,20}) (ds:=[0,1,2,4,8,12,15,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30),(20,12,32),(20,15,35),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1844
  · exact T7_1845
  · exact T7_1846
  · exact T7_1847
theorem T6_534 : sieve roster 2 [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,12,32),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1848
  · exact T7_1849
  · exact T7_1850
  · exact T7_1851
theorem T6_538 : sieve roster 2 [(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24}) (ds:=[0,1,2,4,8,12,20,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40),(24,8,32),(24,12,36),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1864
  · exact T7_1865
  · exact T7_1866
  · exact T7_1867
  · exact T7_1868
  · exact T7_1869
theorem T6_540 : sieve roster 2 [(20,2,22),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,22}) (ds:=[0,1,2,4,8,12,20,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,20,42),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1871
  · exact T7_1872
theorem T6_541 : sieve roster 2 [(20,4,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24}) (ds:=[0,1,2,4,8,12,20,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(24,12,36),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1873
  · exact T7_1874
  · exact T7_1875
  · exact T7_1876
theorem T6_542 : sieve roster 2 [(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28}) (ds:=[0,1,2,4,8,12,20,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40),(28,8,36),(28,12,40),(28,20,48),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1877
  · exact T7_1878
  · exact T7_1879
  · exact T7_1880
  · exact T7_1881
  · exact T7_1882
theorem T6_543 : sieve roster 2 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32}) (ds:=[0,1,2,4,8,12,20,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(20,8,28),(20,12,14),(20,12,15),(20,12,16),(20,12,17),(20,12,18),(20,12,19),(20,12,21),(20,12,22),(20,12,23),(20,12,24),(20,12,25),(20,12,26),(20,12,27),(20,12,28),(20,12,29),(20,12,30),(20,12,31),(20,20,40),(32,4,36),(32,8,40),(32,12,44),(32,20,52),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1883
  · exact T7_1884
  · exact T7_1885
  · exact T7_1886
  · exact T7_1887
  · exact T7_1888
  · exact T7_1889
  · exact T7_1890
  · exact T7_1891
  · exact T7_1892
  · exact T7_1893
  · exact T7_1894
  · exact T7_1895
  · exact T7_1896
  · exact T7_1897
  · exact T7_1898
  · exact T7_1899
  · exact T7_1900
  · exact T7_1901
  · exact T7_1902
  · exact T7_1903
  · exact T7_1904
  · exact T7_1905
  · exact T7_1906
  · exact T7_1907
theorem T6_544 : sieve roster 2 [(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40}) (ds:=[0,1,2,4,8,12,20,40]) (mx:=40) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,8,13),(12,8,14),(12,8,15),(12,8,16),(12,8,17),(12,8,18),(12,8,19),(12,12,24),(20,4,24),(20,8,28),(20,12,32),(20,20,13),(20,20,14),(20,20,15),(20,20,16),(20,20,17),(20,20,18),(20,20,19),(20,20,21),(20,20,22),(20,20,23),(20,20,24),(20,20,28),(20,20,32),(40,2,42),(40,4,44),(40,8,48),(40,12,52),(40,20,60),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1908
  · exact T7_1909
  · exact T7_1910
  · exact T7_1911
  · exact T7_1912
  · exact T7_1913
  · exact T7_1914
  · exact T7_1915
  · exact T7_1916
  · exact T7_1917
  · exact T7_1918
  · exact T7_1919
  · exact T7_1920
  · exact T7_1921
  · exact T7_1922
  · exact T7_1923
  · exact T7_1924
  · exact T7_1925
  · exact T7_1926
  · exact T7_1927
  · exact T7_1928
  · exact T7_1929
  · exact T7_1930
  · exact T7_1931
  · exact T7_1932
  · exact T7_1933
  · exact T7_1934
  · exact T7_1935
  · exact T7_1936
  · exact T7_1937
theorem T5_130 : sieve roster 3 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20}) (ds:=[0,1,2,4,8,12,20]) (mx:=20) (k:=16) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,10),(8,4,11),(8,8,16),(12,2,14),(12,4,16),(12,8,10),(12,8,11),(12,8,13),(12,8,14),(12,8,15),(12,8,16),(12,8,17),(12,8,18),(12,8,19),(12,12,24),(20,1,21),(20,2,22),(20,4,24),(20,8,28),(20,12,32),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_524
  · exact T6_525
  · exact T6_526
  · exact T6_527
  · exact T6_528
  · exact T6_529
  · exact T6_530
  · exact T6_531
  · exact T6_532
  · exact T6_533
  · exact T6_534
  · exact T6_535
  · exact T6_536
  · exact T6_537
  · exact T6_538
  · exact T6_539
  · exact T6_540
  · exact T6_541
  · exact T6_542
  · exact T6_543
  · exact T6_544
theorem row5_130 : sieve roster 3 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_130
end GP130
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16} 8 8 12 ≤ 5 := (cost_packed {0,1,2,4,8,16} 8 8 12 0 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,12,16} 8 4 10 ≤ 5 := (cost_basic {0,1,2,4,8,12,16} 8 4 10).trans (by decide +kernel)
theorem C2 : cash [(8,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F1
theorem T6_630 : sieve roster 2 [(8,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,16} 8 4 11 ≤ 5 := (cost_basic {0,1,2,4,8,12,16} 8 4 11).trans (by decide +kernel)
theorem C3 : cash [(8,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F2
theorem T6_631 : sieve roster 2 [(8,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,12,16} 8 8 10 ≤ 5 := (cost_basic {0,1,2,4,8,12,16} 8 8 10).trans (by decide +kernel)
theorem C4 : cash [(8,8,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F3
theorem T6_632 : sieve roster 2 [(8,8,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,4,8,12,16} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,8,12,16} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C6 : cash [(12,2,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F4
theorem T6_637 : sieve roster 2 [(12,2,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,12,16} 12 4 10 ≤ 4 := (cost_forced {0,1,2,4,8,12,16} 12 4 10).trans (by decide +kernel)
theorem C7 : cash [(12,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F5
theorem T6_638 : sieve roster 2 [(12,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,12,16} 12 4 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,16} 12 4 11).trans (by decide +kernel)
theorem C8 : cash [(12,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F6
theorem T6_639 : sieve roster 2 [(12,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,12,16} 12 4 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,16} 12 4 13).trans (by decide +kernel)
theorem C9 : cash [(12,4,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F7
theorem T6_640 : sieve roster 2 [(12,4,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,12,16} 16 1 17 ≤ 4 := (cost_cut {0,1,2,4,8,12,16} 16 1 17 2 (by decide +kernel)).trans (by decide +kernel)
theorem C10 : cash [(16,1,17),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F8
theorem T6_645 : sieve roster 2 [(16,1,17),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,8,12,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C11 : cash [(16,2,18),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F9
theorem T6_646 : sieve roster 2 [(16,2,18),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,16} 8 8 11 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 11).trans (by decide +kernel)
theorem C12 : cash [(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,8,11,12,16} 16 12 28 ≤ 11 := (cost_basic {0,1,2,4,8,11,12,16} 16 12 28).trans (by decide +kernel)
theorem C13 : cash [(16,12,28),(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,11,12,16}) (by decide +kernel) C12 F11
theorem T7_2322 : sieve roster 1 [(16,12,28),(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,16} 8 8 13 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 13).trans (by decide +kernel)
theorem C14 : cash [(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F12
theorem F13 : fee56 {0,1,2,4,8,12,13,16} 16 13 29 ≤ 11 := (cost_basic {0,1,2,4,8,12,13,16} 16 13 29).trans (by decide +kernel)
theorem C15 : cash [(16,13,29),(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,13,16}) (by decide +kernel) C14 F13
theorem T7_2324 : sieve roster 1 [(16,13,29),(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,12,16} 8 8 14 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 14).trans (by decide +kernel)
theorem C16 : cash [(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F14
theorem F15 : fee56 {0,1,2,4,8,12,14,16} 16 14 30 ≤ 11 := (cost_basic {0,1,2,4,8,12,14,16} 16 14 30).trans (by decide +kernel)
theorem C17 : cash [(16,14,30),(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,16}) (by decide +kernel) C16 F15
theorem T7_2326 : sieve roster 1 [(16,14,30),(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,12,16} 8 8 15 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 15).trans (by decide +kernel)
theorem C18 : cash [(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F16
theorem F17 : fee56 {0,1,2,4,8,12,15,16} 16 15 31 ≤ 11 := (cost_basic {0,1,2,4,8,12,15,16} 16 15 31).trans (by decide +kernel)
theorem C19 : cash [(16,15,31),(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,15,16}) (by decide +kernel) C18 F17
theorem T7_2328 : sieve roster 1 [(16,15,31),(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,12,16} 12 4 14 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 12 4 14).trans (by decide +kernel)
theorem C20 : cash [(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F18
theorem C21 : cash [(16,14,30),(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,16}) (by decide +kernel) C20 F15
theorem T7_2336 : sieve roster 1 [(16,14,30),(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,12,16} 12 4 15 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 12 4 15).trans (by decide +kernel)
theorem C22 : cash [(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F19
theorem C23 : cash [(16,15,31),(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,15,16}) (by decide +kernel) C22 F17
theorem T7_2338 : sieve roster 1 [(16,15,31),(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,12,16} 12 8 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16} 12 8 20).trans (by decide +kernel)
theorem C24 : cash [(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F20
theorem F21 : fee56 {0,1,2,4,8,12,16,20} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,20} 16 16 32).trans (by decide +kernel)
theorem C25 : cash [(16,16,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F21
theorem T7_2340 : sieve roster 1 [(16,16,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,12,16,20} 20 12 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,20} 20 12 32).trans (by decide +kernel)
theorem C26 : cash [(20,12,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F22
theorem T7_2341 : sieve roster 1 [(20,12,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,12,16} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16} 12 12 24).trans (by decide +kernel)
theorem C27 : cash [(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F23
theorem F24 : fee56 {0,1,2,4,8,12,16,24} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,24} 16 12 28).trans (by decide +kernel)
theorem C28 : cash [(16,12,28),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F24
theorem T7_2344 : sieve roster 1 [(16,12,28),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,12,16,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,24} 24 8 32).trans (by decide +kernel)
theorem C29 : cash [(24,8,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F25
theorem T7_2346 : sieve roster 1 [(24,8,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,12,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16} 16 4 20).trans (by decide +kernel)
theorem C30 : cash [(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F26
theorem C31 : cash [(16,16,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F21
theorem T7_2353 : sieve roster 1 [(16,16,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem C32 : cash [(20,12,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F22
theorem T7_2354 : sieve roster 1 [(20,12,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,12,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16} 16 8 24).trans (by decide +kernel)
theorem C33 : cash [(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F27
theorem C34 : cash [(16,12,28),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F24
theorem T7_2357 : sieve roster 1 [(16,12,28),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem C35 : cash [(24,8,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F25
theorem T7_2359 : sieve roster 1 [(24,8,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,12,16} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16} 16 12 28).trans (by decide +kernel)
theorem C36 : cash [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F28
theorem F29 : fee56 {0,1,2,4,8,12,16,28} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,28} 12 12 24).trans (by decide +kernel)
theorem C37 : cash [(12,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F29
theorem T7_2363 : sieve roster 1 [(12,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,12,16,28} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,28} 16 8 24).trans (by decide +kernel)
theorem C38 : cash [(16,8,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F30
theorem T7_2364 : sieve roster 1 [(16,8,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem C39 : cash [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F31 : fee56 {0,1,2,4,8,12,16,28} 16 12 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 14).trans (by decide +kernel)
theorem C40 : cash [(16,12,14),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F31
theorem T7_2365 : sieve roster 1 [(16,12,14),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,12,16,28} 16 12 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 15).trans (by decide +kernel)
theorem C41 : cash [(16,12,15),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F32
theorem T7_2366 : sieve roster 1 [(16,12,15),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,12,16,28} 16 12 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 17).trans (by decide +kernel)
theorem C42 : cash [(16,12,17),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F33
theorem T7_2367 : sieve roster 1 [(16,12,17),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,12,16,28} 16 12 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 18).trans (by decide +kernel)
theorem C43 : cash [(16,12,18),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F34
theorem T7_2368 : sieve roster 1 [(16,12,18),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,12,16,28} 16 12 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 19).trans (by decide +kernel)
theorem C44 : cash [(16,12,19),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F35
theorem T7_2369 : sieve roster 1 [(16,12,19),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,8,12,16,28} 16 12 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 20).trans (by decide +kernel)
theorem C45 : cash [(16,12,20),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F36
theorem T7_2370 : sieve roster 1 [(16,12,20),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,12,16,28} 16 12 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 21).trans (by decide +kernel)
theorem C46 : cash [(16,12,21),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F37
theorem T7_2371 : sieve roster 1 [(16,12,21),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,8,12,16,28} 16 12 22 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 22).trans (by decide +kernel)
theorem C47 : cash [(16,12,22),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F38
theorem T7_2372 : sieve roster 1 [(16,12,22),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,8,12,16,28} 16 12 23 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 23).trans (by decide +kernel)
theorem C48 : cash [(16,12,23),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F39
theorem T7_2373 : sieve roster 1 [(16,12,23),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
end GP145
end MF25.ChapterSix.Table56
end

-- LeanSlice036_2.lean
section
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(16,12,25),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 25 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2375 : sieve roster 1 [(16,12,25),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(16,12,26),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 26 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2376 : sieve roster 1 [(16,12,26),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(16,12,27),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 27 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2377 : sieve roster 1 [(16,12,27),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem F40 : fee56 {0,1,2,4,8,12,16,28} 28 4 32 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,28} 28 4 32).trans (by decide +kernel)
theorem C49 : cash [(28,4,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F40
theorem T7_2379 : sieve roster 1 [(28,4,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,8,12,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16} 16 16 32).trans (by decide +kernel)
theorem C50 : cash [(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F41
theorem F42 : fee56 {0,1,2,4,8,12,16,32} 12 8 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16,32} 12 8 20).trans (by decide +kernel)
theorem C51 : cash [(12,8,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F42
theorem T7_2384 : sieve roster 1 [(12,8,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,8,12,16,32} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16,32} 16 4 20).trans (by decide +kernel)
theorem C52 : cash [(16,4,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F43
theorem T7_2386 : sieve roster 1 [(16,4,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem C53 : cash [(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F44 : fee56 {0,1,2,4,8,12,16,32} 16 16 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 13).trans (by decide +kernel)
theorem C54 : cash [(16,16,13),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F44
theorem T7_2389 : sieve roster 1 [(16,16,13),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F45 : fee56 {0,1,2,4,8,12,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 14).trans (by decide +kernel)
theorem C55 : cash [(16,16,14),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F45
theorem T7_2390 : sieve roster 1 [(16,16,14),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,8,12,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 15).trans (by decide +kernel)
theorem C56 : cash [(16,16,15),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F46
theorem T7_2391 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,8,12,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 17).trans (by decide +kernel)
theorem C57 : cash [(16,16,17),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F47
theorem T7_2392 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,8,12,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 18).trans (by decide +kernel)
theorem C58 : cash [(16,16,18),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F48
theorem T7_2393 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,8,12,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 19).trans (by decide +kernel)
theorem C59 : cash [(16,16,19),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F49
theorem T7_2394 : sieve roster 1 [(16,16,19),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,8,12,16,32} 32 2 34 ≤ 6 := (cost_cut {0,1,2,4,8,12,16,32} 32 2 34 4 (by decide +kernel)).trans (by decide +kernel)
theorem C60 : cash [(32,2,34),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F50
theorem T7_2401 : sieve roster 1 [(32,2,34),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,8,12,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,20} 20 16 36).trans (by decide +kernel)
theorem C61 : cash [(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F51
theorem F52 : fee56 {0,1,2,4,8,12,16,20,36} 36 20 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,16,20,36} 36 20 56).trans (by decide +kernel)
theorem C62 : cash [(36,20,56),(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,36}) (by decide +kernel) C61 F52
theorem L8_714 : sieve roster 0 [(36,20,56),(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C62 (by decide +kernel)
theorem F53 : fee56 {0,1,2,4,8,12,16,20} 20 20 40 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,20} 20 20 40).trans (by decide +kernel)
theorem C63 : cash [(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F53
theorem F54 : fee56 {0,1,2,4,8,12,16,20,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,20,40} 40 16 56).trans (by decide +kernel)
theorem C64 : cash [(40,16,56),(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,40}) (by decide +kernel) C63 F54
theorem L8_715 : sieve roster 0 [(40,16,56),(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C64 (by decide +kernel)
theorem F55 : fee56 {0,1,2,4,8,12,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,24} 16 16 32).trans (by decide +kernel)
theorem C65 : cash [(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F55
theorem F56 : fee56 {0,1,2,4,8,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C66 : cash [(32,24,56),(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C65 F56
theorem L8_717 : sieve roster 0 [(32,24,56),(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C66 (by decide +kernel)
theorem F57 : fee56 {0,1,2,4,8,12,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,24} 24 16 40).trans (by decide +kernel)
theorem C67 : cash [(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F57
theorem F58 : fee56 {0,1,2,4,8,12,16,24,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,24,40} 40 16 56).trans (by decide +kernel)
theorem C68 : cash [(40,16,56),(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,40}) (by decide +kernel) C67 F58
theorem L8_718 : sieve roster 0 [(40,16,56),(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C68 (by decide +kernel)
theorem C69 : cash [(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F51
theorem C70 : cash [(36,20,56),(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,36}) (by decide +kernel) C69 F52
theorem L8_719 : sieve roster 0 [(36,20,56),(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C70 (by decide +kernel)
theorem C71 : cash [(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F53
theorem C72 : cash [(40,16,56),(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,40}) (by decide +kernel) C71 F54
theorem L8_720 : sieve roster 0 [(40,16,56),(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C72 (by decide +kernel)
theorem C73 : cash [(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F55
theorem C74 : cash [(32,24,56),(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C73 F56
theorem L8_722 : sieve roster 0 [(32,24,56),(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C74 (by decide +kernel)
theorem C75 : cash [(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F57
theorem C76 : cash [(40,16,56),(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,40}) (by decide +kernel) C75 F58
theorem L8_723 : sieve roster 0 [(40,16,56),(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C76 (by decide +kernel)
theorem L8_735 : sieve roster 0 [(28,28,56),(16,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_739 : sieve roster 0 [(28,28,56),(16,16,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_740 : sieve roster 0 [(28,28,56),(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F59 : fee56 {0,1,2,4,8,12,16,28} 28 12 40 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,28} 28 12 40).trans (by decide +kernel)
theorem C77 : cash [(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F59
theorem F60 : fee56 {0,1,2,4,8,12,16,28,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,28,40} 40 16 56).trans (by decide +kernel)
theorem C78 : cash [(40,16,56),(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,28,40}) (by decide +kernel) C77 F60
theorem L8_741 : sieve roster 0 [(40,16,56),(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C78 (by decide +kernel)
theorem L8_742 : sieve roster 0 [(28,28,56),(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F61 : fee56 {0,1,2,4,8,12,16,28} 28 16 44 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,28} 28 16 44).trans (by decide +kernel)
theorem C79 : cash [(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F61
theorem F62 : fee56 {0,1,2,4,8,12,16,28,44} 44 12 56 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,28,44} 44 12 56).trans (by decide +kernel)
theorem C80 : cash [(44,12,56),(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,28,44}) (by decide +kernel) C79 F62
theorem L8_743 : sieve roster 0 [(44,12,56),(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C80 (by decide +kernel)
theorem L8_744 : sieve roster 0 [(16,16,32),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_745 : sieve roster 0 [(28,12,40),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_746 : sieve roster 0 [(28,16,44),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_747 : sieve roster 0 [(28,28,17),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_748 : sieve roster 0 [(28,28,18),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_749 : sieve roster 0 [(28,28,19),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_750 : sieve roster 0 [(28,28,20),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_751 : sieve roster 0 [(28,28,21),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_752 : sieve roster 0 [(28,28,22),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_753 : sieve roster 0 [(28,28,23),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_754 : sieve roster 0 [(28,28,24),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_755 : sieve roster 0 [(28,28,25),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_756 : sieve roster 0 [(28,28,26),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_757 : sieve roster 0 [(28,28,27),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_758 : sieve roster 0 [(28,28,29),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_759 : sieve roster 0 [(28,28,30),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_760 : sieve roster 0 [(28,28,31),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_761 : sieve roster 0 [(28,28,32),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_762 : sieve roster 0 [(28,28,36),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_763 : sieve roster 0 [(28,28,40),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_764 : sieve roster 0 [(28,28,44),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F63 : fee56 {0,1,2,4,8,12,16,32} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 12 12 24).trans (by decide +kernel)
theorem C81 : cash [(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F63
theorem C82 : cash [(32,24,56),(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C81 F56
theorem L8_765 : sieve roster 0 [(32,24,56),(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C82 (by decide +kernel)
theorem F64 : fee56 {0,1,2,4,8,12,16,32} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 16 8 24).trans (by decide +kernel)
theorem C83 : cash [(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F64
theorem C84 : cash [(32,24,56),(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C83 F56
theorem L8_766 : sieve roster 0 [(32,24,56),(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C84 (by decide +kernel)
theorem F65 : fee56 {0,1,2,4,8,12,16,32} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,32} 16 12 28).trans (by decide +kernel)
theorem C85 : cash [(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F65
theorem F66 : fee56 {0,1,2,4,8,12,16,28,32} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,28,32} 28 28 56).trans (by decide +kernel)
theorem C86 : cash [(28,28,56),(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,28,32}) (by decide +kernel) C85 F66
theorem L8_767 : sieve roster 0 [(28,28,56),(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C86 (by decide +kernel)
theorem L8_768 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_769 : sieve roster 0 [(28,28,56),(16,16,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F67 : fee56 {0,1,2,4,8,12,16,32} 32 8 40 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,32} 32 8 40).trans (by decide +kernel)
end GP145
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C87 : cash [(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F67
theorem F68 : fee56 {0,1,2,4,8,12,16,32,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,32,40} 40 16 56).trans (by decide +kernel)
theorem C88 : cash [(40,16,56),(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,32,40}) (by decide +kernel) C87 F68
theorem L8_770 : sieve roster 0 [(40,16,56),(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C88 (by decide +kernel)
theorem F69 : fee56 {0,1,2,4,8,12,16,32} 32 12 44 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 32 12 44).trans (by decide +kernel)
theorem C89 : cash [(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F69
theorem F70 : fee56 {0,1,2,4,8,12,16,32,44} 44 12 56 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,32,44} 44 12 56).trans (by decide +kernel)
theorem C90 : cash [(44,12,56),(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,32,44}) (by decide +kernel) C89 F70
theorem L8_771 : sieve roster 0 [(44,12,56),(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C90 (by decide +kernel)
theorem F71 : fee56 {0,1,2,4,8,12,16,32} 32 16 48 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,32} 32 16 48).trans (by decide +kernel)
theorem C91 : cash [(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 36 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F71
theorem F72 : fee56 {0,1,2,4,8,12,16,32,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32,48} 48 8 56).trans (by decide +kernel)
theorem C92 : cash [(48,8,56),(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,32,48}) (by decide +kernel) C91 F72
theorem L8_772 : sieve roster 0 [(48,8,56),(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C92 (by decide +kernel)
theorem T7_2323 : sieve roster 1 [(16,16,32),(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16,32}) (ds:=[0,1,2,4,8,11,12,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2325 : sieve roster 1 [(16,16,32),(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16,32}) (ds:=[0,1,2,4,8,12,13,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2327 : sieve roster 1 [(16,16,32),(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2329 : sieve roster 1 [(16,16,32),(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2337 : sieve roster 1 [(16,16,32),(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2339 : sieve roster 1 [(16,16,32),(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2342 : sieve roster 1 [(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_714
theorem T7_2343 : sieve roster 1 [(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_715
theorem T7_2345 : sieve roster 1 [(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_717
theorem T7_2347 : sieve roster 1 [(24,12,36),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2348 : sieve roster 1 [(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_718
theorem T7_2349 : sieve roster 1 [(24,24,48),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2355 : sieve roster 1 [(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_719
theorem T7_2356 : sieve roster 1 [(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_720
theorem T7_2358 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_722
theorem T7_2360 : sieve roster 1 [(24,12,36),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2361 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_723
theorem T7_2362 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2374 : sieve roster 1 [(16,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,28}) (ds:=[0,1,2,4,8,12,16,24,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_735
theorem T7_2378 : sieve roster 1 [(16,16,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_739
theorem T7_2380 : sieve roster 1 [(28,8,36),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,36}) (ds:=[0,1,2,4,8,12,16,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2381 : sieve roster 1 [(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,40}) (ds:=[0,1,2,4,8,12,16,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_740
  · exact L8_741
theorem T7_2382 : sieve roster 1 [(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,44}) (ds:=[0,1,2,4,8,12,16,28,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_742
  · exact L8_743
theorem T7_2383 : sieve roster 1 [(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,56}) (ds:=[0,1,2,4,8,12,16,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(28,12,40),(28,16,44),(28,28,17),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,36),(28,28,40),(28,28,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_744
  · exact L8_745
  · exact L8_746
  · exact L8_747
  · exact L8_748
  · exact L8_749
  · exact L8_750
  · exact L8_751
  · exact L8_752
  · exact L8_753
  · exact L8_754
  · exact L8_755
  · exact L8_756
  · exact L8_757
  · exact L8_758
  · exact L8_759
  · exact L8_760
  · exact L8_761
  · exact L8_762
  · exact L8_763
  · exact L8_764
theorem T7_2385 : sieve roster 1 [(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_765
theorem T7_2387 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_766
theorem T7_2388 : sieve roster 1 [(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_767
theorem T7_2395 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,32}) (ds:=[0,1,2,4,8,12,16,20,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2396 : sieve roster 1 [(16,16,21),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,21,32}) (ds:=[0,1,2,4,8,12,16,21,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2397 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,22,32}) (ds:=[0,1,2,4,8,12,16,22,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2398 : sieve roster 1 [(16,16,23),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,23,32}) (ds:=[0,1,2,4,8,12,16,23,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2399 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_768
theorem T7_2400 : sieve roster 1 [(16,16,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_769
theorem T7_2402 : sieve roster 1 [(32,4,36),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,36}) (ds:=[0,1,2,4,8,12,16,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2403 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,40}) (ds:=[0,1,2,4,8,12,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_770
theorem T7_2404 : sieve roster 1 [(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,44}) (ds:=[0,1,2,4,8,12,16,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_771
theorem T7_2405 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_772
theorem T7_2406 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_633 : sieve roster 2 [(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16}) (ds:=[0,1,2,4,8,11,12,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2322
  · exact T7_2323
theorem T6_634 : sieve roster 2 [(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16}) (ds:=[0,1,2,4,8,12,13,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,13,29),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2324
  · exact T7_2325
theorem T6_635 : sieve roster 2 [(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2326
  · exact T7_2327
theorem T6_636 : sieve roster 2 [(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,15,31),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2328
  · exact T7_2329
theorem T6_641 : sieve roster 2 [(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2336
  · exact T7_2337
theorem T6_642 : sieve roster 2 [(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,15,31),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2338
  · exact T7_2339
end GP145
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T6_643 : sieve roster 2 [(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,12,32),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2340
  · exact T7_2341
  · exact T7_2342
  · exact T7_2343
theorem T6_644 : sieve roster 2 [(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,8,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2344
  · exact T7_2345
  · exact T7_2346
  · exact T7_2347
  · exact T7_2348
  · exact T7_2349
theorem T6_647 : sieve roster 2 [(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,12,32),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2353
  · exact T7_2354
  · exact T7_2355
  · exact T7_2356
theorem T6_648 : sieve roster 2 [(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,8,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2357
  · exact T7_2358
  · exact T7_2359
  · exact T7_2360
  · exact T7_2361
  · exact T7_2362
theorem T6_649 : sieve roster 2 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28}) (ds:=[0,1,2,4,8,12,16,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(16,8,24),(16,12,14),(16,12,15),(16,12,17),(16,12,18),(16,12,19),(16,12,20),(16,12,21),(16,12,22),(16,12,23),(16,12,24),(16,12,25),(16,12,26),(16,12,27),(16,16,32),(28,4,32),(28,8,36),(28,12,40),(28,16,44),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2363
  · exact T7_2364
  · exact T7_2365
  · exact T7_2366
  · exact T7_2367
  · exact T7_2368
  · exact T7_2369
  · exact T7_2370
  · exact T7_2371
  · exact T7_2372
  · exact T7_2373
  · exact T7_2374
  · exact T7_2375
  · exact T7_2376
  · exact T7_2377
  · exact T7_2378
  · exact T7_2379
  · exact T7_2380
  · exact T7_2381
  · exact T7_2382
  · exact T7_2383
theorem T6_650 : sieve roster 2 [(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,8,20),(12,12,24),(16,4,20),(16,8,24),(16,12,28),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,2,34),(32,4,36),(32,8,40),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2384
  · exact T7_2385
  · exact T7_2386
  · exact T7_2387
  · exact T7_2388
  · exact T7_2389
  · exact T7_2390
  · exact T7_2391
  · exact T7_2392
  · exact T7_2393
  · exact T7_2394
  · exact T7_2395
  · exact T7_2396
  · exact T7_2397
  · exact T7_2398
  · exact T7_2399
  · exact T7_2400
  · exact T7_2401
  · exact T7_2402
  · exact T7_2403
  · exact T7_2404
  · exact T7_2405
  · exact T7_2406
theorem T5_145 : sieve roster 3 [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16}) (ds:=[0,1,2,4,8,12,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,10),(8,4,11),(8,8,10),(8,8,11),(8,8,13),(8,8,14),(8,8,15),(12,2,14),(12,4,10),(12,4,11),(12,4,13),(12,4,14),(12,4,15),(12,8,20),(12,12,24),(16,1,17),(16,2,18),(16,4,20),(16,8,24),(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_630
  · exact T6_631
  · exact T6_632
  · exact T6_633
  · exact T6_634
  · exact T6_635
  · exact T6_636
  · exact T6_637
  · exact T6_638
  · exact T6_639
  · exact T6_640
  · exact T6_641
  · exact T6_642
  · exact T6_643
  · exact T6_644
  · exact T6_645
  · exact T6_646
  · exact T6_647
  · exact T6_648
  · exact T6_649
  · exact T6_650
theorem row5_145 : sieve roster 3 [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_145
end GP145
end MF25.ChapterSix.Table56
end
