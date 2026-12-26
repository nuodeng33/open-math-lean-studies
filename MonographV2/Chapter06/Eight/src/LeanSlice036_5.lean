import QuickCut
import Deficit
import LeanSlice036_4
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6} 6 6 12 ≤ 5 := (cost_packed {0,1,2,4,6} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,12} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,6,12} 12 12 24).trans (by decide +kernel)
theorem C2 : cash [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 16 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,6,12,24} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6,12,24} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(6,4,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F2
theorem T6_292 : sieve roster 2 [(6,4,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,6,12,24} 6 6 9 ≤ 4 := (cost_basic {0,1,2,4,6,12,24} 6 6 9).trans (by decide +kernel)
theorem C4 : cash [(6,6,9),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F3
theorem T6_293 : sieve roster 2 [(6,6,9),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem B0 : gpK [(6,6,11),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 6 6 11 [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_295 : sieve roster 2 [(6,6,11),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem C5 : cash [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 17 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,4,6,12,24} 12 1 13 ≤ 3 := (cost_cut {0,1,2,4,6,12,24} 12 1 13 2 (by decide +kernel)).trans (by decide +kernel)
theorem C6 : cash [(12,1,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C5 F4
theorem T6_296 : sieve roster 2 [(12,1,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,12,24} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,6,12,24} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C7 : cash [(12,2,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F5
theorem T6_297 : sieve roster 2 [(12,2,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,12,24} 12 12 9 ≤ 3 := (cost_packed {0,1,2,4,6,12,24} 12 12 9 8 (by decide +kernel)).trans (by decide +kernel)
theorem C8 : cash [(12,12,9),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C5 F6
theorem T6_300 : sieve roster 2 [(12,12,9),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,12,24} 12 12 10 ≤ 4 := (cost_forced {0,1,2,4,6,12,24} 12 12 10).trans (by decide +kernel)
theorem C9 : cash [(12,12,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F7
theorem T6_301 : sieve roster 2 [(12,12,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,6,12,24} 12 12 11 ≤ 4 := (cost_forced {0,1,2,4,6,12,24} 12 12 11).trans (by decide +kernel)
theorem C10 : cash [(12,12,11),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F8
theorem T6_302 : sieve roster 2 [(12,12,11),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,6,12,24} 24 1 25 ≤ 4 := (cost_cut {0,1,2,4,6,12,24} 24 1 25 2 (by decide +kernel)).trans (by decide +kernel)
theorem C11 : cash [(24,1,25),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F9
theorem T6_307 : sieve roster 2 [(24,1,25),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,6,12,24} 6 6 10 ≤ 5 := (cost_basic {0,1,2,4,6,12,24} 6 6 10).trans (by decide +kernel)
theorem C12 : cash [(6,6,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F10
theorem F11 : fee56 {0,1,2,4,6,10,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,6,10,12,24} 24 12 36).trans (by decide +kernel)
theorem C13 : cash [(24,12,36),(6,6,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C12 F11
theorem T7_1003 : sieve roster 1 [(24,12,36),(6,6,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,6,12,24} 12 4 16 ≤ 6 := (cost_basic {0,1,2,4,6,12,24} 12 4 16).trans (by decide +kernel)
theorem C14 : cash [(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F12
theorem F13 : fee56 {0,1,2,4,6,12,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,24} 16 16 32).trans (by decide +kernel)
theorem C15 : cash [(16,16,32),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C14 F13
theorem T7_1011 : sieve roster 1 [(16,16,32),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,6,12,16,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,24} 24 12 36).trans (by decide +kernel)
theorem C16 : cash [(24,12,36),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C14 F14
theorem T7_1012 : sieve roster 1 [(24,12,36),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,6,12,24} 12 6 18 ≤ 7 := (cost_basic {0,1,2,4,6,12,24} 12 6 18).trans (by decide +kernel)
theorem C17 : cash [(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F15
theorem F16 : fee56 {0,1,2,4,6,12,18,24} 18 12 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,18,24} 18 12 30).trans (by decide +kernel)
theorem C18 : cash [(18,12,30),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,24}) (by decide +kernel) C17 F16
theorem T7_1015 : sieve roster 1 [(18,12,30),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,12,18,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,18,24} 24 6 30).trans (by decide +kernel)
theorem C19 : cash [(24,6,30),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,24}) (by decide +kernel) C17 F17
theorem T7_1017 : sieve roster 1 [(24,6,30),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,6,12,24} 12 12 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,24} 12 12 13).trans (by decide +kernel)
theorem C20 : cash [(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C5 F18
theorem F19 : fee56 {0,1,2,4,6,12,13,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,13,24} 24 6 30).trans (by decide +kernel)
theorem C21 : cash [(24,6,30),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,13,24}) (by decide +kernel) C20 F19
theorem T7_1027 : sieve roster 1 [(24,6,30),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,6,12,13,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,4,6,12,13,24} 24 12 36).trans (by decide +kernel)
theorem C22 : cash [(24,12,36),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,13,24}) (by decide +kernel) C20 F20
theorem T7_1028 : sieve roster 1 [(24,12,36),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem C23 : cash [(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F18
theorem F21 : fee56 {0,1,2,4,6,12,13,24} 24 13 37 ≤ 11 := (cost_basic {0,1,2,4,6,12,13,24} 24 13 37).trans (by decide +kernel)
theorem C24 : cash [(24,13,37),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,13,24}) (by decide +kernel) C23 F21
theorem T7_1029 : sieve roster 1 [(24,13,37),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,6,12,24} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,6,12,24} 12 12 14).trans (by decide +kernel)
theorem C25 : cash [(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F22
theorem F23 : fee56 {0,1,2,4,6,12,14,24} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,24} 14 14 28).trans (by decide +kernel)
theorem C26 : cash [(14,14,28),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,24}) (by decide +kernel) C25 F23
theorem T7_1031 : sieve roster 1 [(14,14,28),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem C27 : cash [(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C5 F22
theorem F24 : fee56 {0,1,2,4,6,12,14,24} 24 4 28 ≤ 8 := (cost_basic {0,1,2,4,6,12,14,24} 24 4 28).trans (by decide +kernel)
theorem C28 : cash [(24,4,28),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,14,24}) (by decide +kernel) C27 F24
theorem T7_1032 : sieve roster 1 [(24,4,28),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,6,12,14,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,14,24} 24 6 30).trans (by decide +kernel)
theorem C29 : cash [(24,6,30),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,24}) (by decide +kernel) C27 F25
theorem T7_1033 : sieve roster 1 [(24,6,30),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,6,12,14,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,24} 24 12 36).trans (by decide +kernel)
theorem C30 : cash [(24,12,36),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,24}) (by decide +kernel) C25 F26
theorem T7_1034 : sieve roster 1 [(24,12,36),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,6,12,24} 12 12 16 ≤ 7 := (cost_forced {0,1,2,4,6,12,24} 12 12 16).trans (by decide +kernel)
theorem C31 : cash [(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F27
theorem F28 : fee56 {0,1,2,4,6,12,16,24} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,6,12,16,24} 16 12 28).trans (by decide +kernel)
theorem C32 : cash [(16,12,28),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C31 F28
theorem T7_1037 : sieve roster 1 [(16,12,28),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem C33 : cash [(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C5 F27
theorem F29 : fee56 {0,1,2,4,6,12,16,24} 24 4 28 ≤ 8 := (cost_basic {0,1,2,4,6,12,16,24} 24 4 28).trans (by decide +kernel)
theorem C34 : cash [(24,4,28),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C33 F29
theorem T7_1039 : sieve roster 1 [(24,4,28),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,6,12,16,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,16,24} 24 6 30).trans (by decide +kernel)
theorem C35 : cash [(24,6,30),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C31 F30
theorem T7_1040 : sieve roster 1 [(24,6,30),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,6,12,24} 12 12 18 ≤ 8 := (cost_basic {0,1,2,4,6,12,24} 12 12 18).trans (by decide +kernel)
theorem C36 : cash [(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F31
theorem F32 : fee56 {0,1,2,4,6,12,18,24} 24 4 28 ≤ 8 := (cost_basic {0,1,2,4,6,12,18,24} 24 4 28).trans (by decide +kernel)
theorem C37 : cash [(24,4,28),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,24}) (by decide +kernel) C36 F32
theorem T7_1046 : sieve roster 1 [(24,4,28),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,6,12,24} 24 2 26 ≤ 5 := (cost_cut {0,1,2,4,6,12,24} 24 2 26 4 (by decide +kernel)).trans (by decide +kernel)
theorem C38 : cash [(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C5 F33
theorem F34 : fee56 {0,1,2,4,6,12,24,26} 24 24 48 ≤ 10 := (cost_basic {0,1,2,4,6,12,24,26} 24 24 48).trans (by decide +kernel)
theorem C39 : cash [(24,24,48),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,26}) (by decide +kernel) C38 F34
theorem T7_1053 : sieve roster 1 [(24,24,48),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,6,12,24,26} 26 12 38 ≤ 10 := (cost_basic {0,1,2,4,6,12,24,26} 26 12 38).trans (by decide +kernel)
theorem C40 : cash [(26,12,38),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,26}) (by decide +kernel) C38 F35
theorem T7_1054 : sieve roster 1 [(26,12,38),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem C41 : cash [(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F33
theorem F36 : fee56 {0,1,2,4,6,12,24,26} 26 24 50 ≤ 11 := (cost_basic {0,1,2,4,6,12,24,26} 26 24 50).trans (by decide +kernel)
theorem C42 : cash [(26,24,50),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,26}) (by decide +kernel) C41 F36
theorem T7_1055 : sieve roster 1 [(26,24,50),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,6,12,24} 24 4 28 ≤ 7 := (cost_basic {0,1,2,4,6,12,24} 24 4 28).trans (by decide +kernel)
theorem C43 : cash [(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F37
theorem F38 : fee56 {0,1,2,4,6,12,24,28} 24 12 36 ≤ 9 := (cost_basic {0,1,2,4,6,12,24,28} 24 12 36).trans (by decide +kernel)
theorem C44 : cash [(24,12,36),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,28}) (by decide +kernel) C43 F38
theorem T7_1057 : sieve roster 1 [(24,12,36),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,6,12,24,28} 28 6 34 ≤ 9 := (cost_basic {0,1,2,4,6,12,24,28} 28 6 34).trans (by decide +kernel)
theorem C45 : cash [(28,6,34),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,28}) (by decide +kernel) C43 F39
theorem T7_1059 : sieve roster 1 [(28,6,34),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem C46 : cash [(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F40 : fee56 {0,1,2,4,6,12,24,30} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,30} 12 12 14).trans (by decide +kernel)
theorem C47 : cash [(12,12,14),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F40
theorem T7_1063 : sieve roster 1 [(12,12,14),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,6,12,24,30} 12 12 15 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,30} 12 12 15).trans (by decide +kernel)
theorem C48 : cash [(12,12,15),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F41
theorem T7_1064 : sieve roster 1 [(12,12,15),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
end GP79
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem F42 : fee56 {0,1,2,4,6,12,24,30} 12 12 16 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,30} 12 12 16).trans (by decide +kernel)
theorem C49 : cash [(12,12,16),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F42
theorem T7_1065 : sieve roster 1 [(12,12,16),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,6,12,24,30} 12 12 17 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,30} 12 12 17).trans (by decide +kernel)
theorem C50 : cash [(12,12,17),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F43
theorem T7_1066 : sieve roster 1 [(12,12,17),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem F44 : fee56 {0,1,2,4,6,12,24} 24 6 30 ≤ 8 := (cost_basic {0,1,2,4,6,12,24} 24 6 30).trans (by decide +kernel)
theorem C51 : cash [(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F44
theorem F45 : fee56 {0,1,2,4,6,12,24,30} 12 12 18 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 12 12 18).trans (by decide +kernel)
theorem C52 : cash [(12,12,18),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F45
theorem T7_1067 : sieve roster 1 [(12,12,18),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,6,12,24,30} 12 12 19 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 12 12 19).trans (by decide +kernel)
theorem C53 : cash [(12,12,19),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F46
theorem T7_1068 : sieve roster 1 [(12,12,19),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,6,12,24,30} 12 12 20 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 12 12 20).trans (by decide +kernel)
theorem C54 : cash [(12,12,20),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F47
theorem T7_1069 : sieve roster 1 [(12,12,20),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,6,12,24,30} 12 12 21 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 12 12 21).trans (by decide +kernel)
theorem C55 : cash [(12,12,21),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F48
theorem T7_1070 : sieve roster 1 [(12,12,21),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,6,12,24,30} 12 12 22 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 12 12 22).trans (by decide +kernel)
theorem C56 : cash [(12,12,22),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F49
theorem T7_1071 : sieve roster 1 [(12,12,22),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,6,12,24,30} 12 12 23 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 12 12 23).trans (by decide +kernel)
theorem C57 : cash [(12,12,23),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F50
theorem T7_1072 : sieve roster 1 [(12,12,23),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,6,12,24,30} 24 6 14 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 14).trans (by decide +kernel)
theorem C58 : cash [(24,6,14),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F51
theorem T7_1073 : sieve roster 1 [(24,6,14),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem F52 : fee56 {0,1,2,4,6,12,24,30} 24 6 15 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 15).trans (by decide +kernel)
theorem C59 : cash [(24,6,15),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F52
theorem T7_1074 : sieve roster 1 [(24,6,15),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F53 : fee56 {0,1,2,4,6,12,24,30} 24 6 16 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 16).trans (by decide +kernel)
theorem C60 : cash [(24,6,16),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F53
theorem T7_1075 : sieve roster 1 [(24,6,16),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem F54 : fee56 {0,1,2,4,6,12,24,30} 24 6 17 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 17).trans (by decide +kernel)
theorem C61 : cash [(24,6,17),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F54
theorem T7_1076 : sieve roster 1 [(24,6,17),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C61 _) _) (by decide +kernel))
theorem F55 : fee56 {0,1,2,4,6,12,24,30} 24 6 18 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 18).trans (by decide +kernel)
theorem C62 : cash [(24,6,18),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F55
theorem T7_1077 : sieve roster 1 [(24,6,18),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C62 _) _) (by decide +kernel))
theorem F56 : fee56 {0,1,2,4,6,12,24,30} 24 6 19 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 19).trans (by decide +kernel)
theorem C63 : cash [(24,6,19),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F56
theorem T7_1078 : sieve roster 1 [(24,6,19),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C63 _) _) (by decide +kernel))
theorem F57 : fee56 {0,1,2,4,6,12,24,30} 24 6 20 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 20).trans (by decide +kernel)
theorem C64 : cash [(24,6,20),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F57
theorem T7_1079 : sieve roster 1 [(24,6,20),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C64 _) _) (by decide +kernel))
theorem F58 : fee56 {0,1,2,4,6,12,24,30} 24 6 21 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 21).trans (by decide +kernel)
theorem C65 : cash [(24,6,21),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F58
theorem T7_1080 : sieve roster 1 [(24,6,21),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C65 _) _) (by decide +kernel))
theorem F59 : fee56 {0,1,2,4,6,12,24,30} 24 6 22 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 22).trans (by decide +kernel)
theorem C66 : cash [(24,6,22),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F59
theorem T7_1081 : sieve roster 1 [(24,6,22),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C66 _) _) (by decide +kernel))
theorem F60 : fee56 {0,1,2,4,6,12,24,30} 24 6 23 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 23).trans (by decide +kernel)
theorem C67 : cash [(24,6,23),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F60
theorem T7_1082 : sieve roster 1 [(24,6,23),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C67 _) _) (by decide +kernel))
theorem F61 : fee56 {0,1,2,4,6,12,24,30} 24 6 25 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 25).trans (by decide +kernel)
theorem C68 : cash [(24,6,25),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F61
theorem T7_1083 : sieve roster 1 [(24,6,25),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C68 _) _) (by decide +kernel))
theorem F62 : fee56 {0,1,2,4,6,12,24,30} 24 6 26 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 26).trans (by decide +kernel)
theorem C69 : cash [(24,6,26),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F62
theorem T7_1084 : sieve roster 1 [(24,6,26),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C69 _) _) (by decide +kernel))
theorem F63 : fee56 {0,1,2,4,6,12,24,30} 24 6 27 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,30} 24 6 27).trans (by decide +kernel)
theorem C70 : cash [(24,6,27),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C46 F63
theorem T7_1085 : sieve roster 1 [(24,6,27),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C70 _) _) (by decide +kernel))
theorem F64 : fee56 {0,1,2,4,6,12,24,30} 24 6 28 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 24 6 28).trans (by decide +kernel)
theorem C71 : cash [(24,6,28),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F64
theorem T7_1086 : sieve roster 1 [(24,6,28),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C71 _) _) (by decide +kernel))
theorem F65 : fee56 {0,1,2,4,6,12,24,30} 24 6 29 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 24 6 29).trans (by decide +kernel)
theorem C72 : cash [(24,6,29),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F65
theorem T7_1087 : sieve roster 1 [(24,6,29),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C72 _) _) (by decide +kernel))
theorem F66 : fee56 {0,1,2,4,6,12,24,30} 30 4 34 ≤ 8 := (cost_basic {0,1,2,4,6,12,24,30} 30 4 34).trans (by decide +kernel)
theorem C73 : cash [(30,4,34),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,30}) (by decide +kernel) C51 F66
theorem T7_1090 : sieve roster 1 [(30,4,34),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C73 _) _) (by decide +kernel))
theorem F67 : fee56 {0,1,2,4,6,12,24} 24 12 36 ≤ 9 := (cost_basic {0,1,2,4,6,12,24} 24 12 36).trans (by decide +kernel)
theorem C74 : cash [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F67
theorem F68 : fee56 {0,1,2,4,6,12,24,36} 12 6 18 ≤ 7 := (cost_basic {0,1,2,4,6,12,24,36} 12 6 18).trans (by decide +kernel)
theorem C75 : cash [(12,6,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F68
theorem T7_1095 : sieve roster 1 [(12,6,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C75 _) _) (by decide +kernel))
theorem C76 : cash [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F69 : fee56 {0,1,2,4,6,12,24,36} 12 12 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 12 12 13).trans (by decide +kernel)
theorem C77 : cash [(12,12,13),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F69
theorem T7_1096 : sieve roster 1 [(12,12,13),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C77 _) _) (by decide +kernel))
theorem F70 : fee56 {0,1,2,4,6,12,24,36} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,36} 12 12 14).trans (by decide +kernel)
theorem C78 : cash [(12,12,14),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F70
theorem T7_1097 : sieve roster 1 [(12,12,14),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C78 _) _) (by decide +kernel))
theorem F71 : fee56 {0,1,2,4,6,12,24,36} 12 12 15 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,36} 12 12 15).trans (by decide +kernel)
theorem C79 : cash [(12,12,15),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F71
theorem T7_1098 : sieve roster 1 [(12,12,15),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C79 _) _) (by decide +kernel))
theorem F72 : fee56 {0,1,2,4,6,12,24,36} 12 12 16 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,36} 12 12 16).trans (by decide +kernel)
theorem C80 : cash [(12,12,16),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F72
theorem T7_1099 : sieve roster 1 [(12,12,16),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C80 _) _) (by decide +kernel))
theorem F73 : fee56 {0,1,2,4,6,12,24,36} 12 12 17 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,36} 12 12 17).trans (by decide +kernel)
theorem C81 : cash [(12,12,17),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F73
theorem T7_1100 : sieve roster 1 [(12,12,17),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C81 _) _) (by decide +kernel))
theorem B1 : gpK [(12,12,19),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 19 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1102 : sieve roster 1 [(12,12,19),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(12,12,20),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 20 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1103 : sieve roster 1 [(12,12,20),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem B3 : gpK [(12,12,21),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 21 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1104 : sieve roster 1 [(12,12,21),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem B4 : gpK [(12,12,22),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 22 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1105 : sieve roster 1 [(12,12,22),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem B5 : gpK [(12,12,23),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 23 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1106 : sieve roster 1 [(12,12,23),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem F74 : fee56 {0,1,2,4,6,12,24,36} 24 4 28 ≤ 7 := (cost_basic {0,1,2,4,6,12,24,36} 24 4 28).trans (by decide +kernel)
theorem C82 : cash [(24,4,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F74
theorem T7_1107 : sieve roster 1 [(24,4,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C82 _) _) (by decide +kernel))
theorem F75 : fee56 {0,1,2,4,6,12,24,36} 24 12 13 ≤ 2 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 13).trans (by decide +kernel)
theorem C83 : cash [(24,12,13),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F75
theorem T7_1109 : sieve roster 1 [(24,12,13),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C83 _) _) (by decide +kernel))
theorem F76 : fee56 {0,1,2,4,6,12,24,36} 24 12 14 ≤ 3 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 14).trans (by decide +kernel)
theorem C84 : cash [(24,12,14),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F76
theorem T7_1110 : sieve roster 1 [(24,12,14),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C84 _) _) (by decide +kernel))
theorem F77 : fee56 {0,1,2,4,6,12,24,36} 24 12 15 ≤ 3 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 15).trans (by decide +kernel)
theorem C85 : cash [(24,12,15),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F77
theorem T7_1111 : sieve roster 1 [(24,12,15),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C85 _) _) (by decide +kernel))
end GP79
end MF25.ChapterSix.Table56
