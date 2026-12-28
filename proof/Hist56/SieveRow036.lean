module
public import Hist56.Cuts
public import Hist56.Partial36B
import all Mathlib.Data.List.Sort

@[expose] public section

-- LeanSlice036_5.lean
section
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
end

-- LeanSlice036_6.lean
section
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem F78 : fee56 {0,1,2,4,6,12,24,36} 24 12 16 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 16).trans (by decide +kernel)
theorem C86 : cash [(24,12,16),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F78
theorem T7_1112 : sieve roster 1 [(24,12,16),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C86 _) _) (by decide +kernel))
theorem F79 : fee56 {0,1,2,4,6,12,24,36} 24 12 17 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 17).trans (by decide +kernel)
theorem C87 : cash [(24,12,17),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F79
theorem T7_1113 : sieve roster 1 [(24,12,17),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C87 _) _) (by decide +kernel))
theorem F80 : fee56 {0,1,2,4,6,12,24,36} 24 12 18 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 18).trans (by decide +kernel)
theorem C88 : cash [(24,12,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F80
theorem T7_1114 : sieve roster 1 [(24,12,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C88 _) _) (by decide +kernel))
theorem F81 : fee56 {0,1,2,4,6,12,24,36} 24 12 19 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 19).trans (by decide +kernel)
theorem C89 : cash [(24,12,19),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F81
theorem T7_1115 : sieve roster 1 [(24,12,19),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C89 _) _) (by decide +kernel))
theorem F82 : fee56 {0,1,2,4,6,12,24,36} 24 12 20 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 20).trans (by decide +kernel)
theorem C90 : cash [(24,12,20),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F82
theorem T7_1116 : sieve roster 1 [(24,12,20),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C90 _) _) (by decide +kernel))
theorem F83 : fee56 {0,1,2,4,6,12,24,36} 24 12 21 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 21).trans (by decide +kernel)
theorem C91 : cash [(24,12,21),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F83
theorem T7_1117 : sieve roster 1 [(24,12,21),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C91 _) _) (by decide +kernel))
theorem F84 : fee56 {0,1,2,4,6,12,24,36} 24 12 22 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 22).trans (by decide +kernel)
theorem C92 : cash [(24,12,22),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F84
theorem T7_1118 : sieve roster 1 [(24,12,22),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C92 _) _) (by decide +kernel))
theorem F85 : fee56 {0,1,2,4,6,12,24,36} 24 12 23 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 23).trans (by decide +kernel)
theorem C93 : cash [(24,12,23),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F85
theorem T7_1119 : sieve roster 1 [(24,12,23),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C93 _) _) (by decide +kernel))
theorem F86 : fee56 {0,1,2,4,6,12,24,36} 24 12 25 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 25).trans (by decide +kernel)
theorem C94 : cash [(24,12,25),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F86
theorem T7_1120 : sieve roster 1 [(24,12,25),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C94 _) _) (by decide +kernel))
theorem F87 : fee56 {0,1,2,4,6,12,24,36} 24 12 26 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 26).trans (by decide +kernel)
theorem C95 : cash [(24,12,26),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F87
theorem T7_1121 : sieve roster 1 [(24,12,26),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C95 _) _) (by decide +kernel))
theorem F88 : fee56 {0,1,2,4,6,12,24,36} 24 12 27 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 27).trans (by decide +kernel)
theorem C96 : cash [(24,12,27),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F88
theorem T7_1122 : sieve roster 1 [(24,12,27),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C96 _) _) (by decide +kernel))
theorem B6 : gpK [(24,12,29),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 29 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1124 : sieve roster 1 [(24,12,29),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem B7 : gpK [(24,12,31),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 31 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1126 : sieve roster 1 [(24,12,31),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B7
theorem B8 : gpK [(24,12,32),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 32 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1127 : sieve roster 1 [(24,12,32),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B8
theorem B9 : gpK [(24,12,33),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 33 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1128 : sieve roster 1 [(24,12,33),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B9
theorem B10 : gpK [(24,12,34),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 34 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1129 : sieve roster 1 [(24,12,34),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B10
theorem B11 : gpK [(24,12,35),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 35 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1130 : sieve roster 1 [(24,12,35),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B11
theorem F89 : fee56 {0,1,2,4,6,12,24,36} 36 2 38 ≤ 6 := (cost_cut {0,1,2,4,6,12,24,36} 36 2 38 4 (by decide +kernel)).trans (by decide +kernel)
theorem C97 : cash [(36,2,38),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F89
theorem T7_1132 : sieve roster 1 [(36,2,38),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C97 _) _) (by decide +kernel))
theorem C98 : cash [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 27 := (tab_basic _).trans (by decide +kernel)
theorem F90 : fee56 {0,1,2,4,6,12,24,48} 6 6 11 ≤ 5 := (cost_packed {0,1,2,4,6,12,24,48} 6 6 11 8 (by decide +kernel)).trans (by decide +kernel)
theorem C99 : cash [(6,6,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F90
theorem T7_1138 : sieve roster 1 [(6,6,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C99 _) _) (by decide +kernel))
theorem F91 : fee56 {0,1,2,4,6,12,24} 24 24 48 ≤ 10 := (cost_basic {0,1,2,4,6,12,24} 24 24 48).trans (by decide +kernel)
theorem C100 : cash [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 26 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F91
theorem F92 : fee56 {0,1,2,4,6,12,24,48} 12 4 16 ≤ 6 := (cost_basic {0,1,2,4,6,12,24,48} 12 4 16).trans (by decide +kernel)
theorem C101 : cash [(12,4,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F92
theorem T7_1139 : sieve roster 1 [(12,4,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C101 _) _) (by decide +kernel))
theorem F93 : fee56 {0,1,2,4,6,12,24,48} 12 12 11 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 11).trans (by decide +kernel)
theorem C102 : cash [(12,12,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F93
theorem T7_1141 : sieve roster 1 [(12,12,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C102 _) _) (by decide +kernel))
theorem F94 : fee56 {0,1,2,4,6,12,24,48} 12 12 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 13).trans (by decide +kernel)
theorem C103 : cash [(12,12,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F94
theorem T7_1142 : sieve roster 1 [(12,12,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C103 _) _) (by decide +kernel))
theorem F95 : fee56 {0,1,2,4,6,12,24,48} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 14).trans (by decide +kernel)
theorem C104 : cash [(12,12,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F95
theorem T7_1143 : sieve roster 1 [(12,12,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C104 _) _) (by decide +kernel))
theorem F96 : fee56 {0,1,2,4,6,12,24,48} 12 12 15 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 15).trans (by decide +kernel)
theorem C105 : cash [(12,12,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F96
theorem T7_1144 : sieve roster 1 [(12,12,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C105 _) _) (by decide +kernel))
theorem B12 : gpK [(12,12,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 17 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1146 : sieve roster 1 [(12,12,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B12
theorem B13 : gpK [(12,12,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 19 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1148 : sieve roster 1 [(12,12,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B13
theorem B14 : gpK [(12,12,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 20 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1149 : sieve roster 1 [(12,12,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B14
theorem B15 : gpK [(12,12,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 21 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1150 : sieve roster 1 [(12,12,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B15
theorem B16 : gpK [(12,12,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 22 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1151 : sieve roster 1 [(12,12,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B16
theorem B17 : gpK [(12,12,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 23 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1152 : sieve roster 1 [(12,12,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B17
theorem F97 : fee56 {0,1,2,4,6,12,24,48} 24 2 26 ≤ 5 := (cost_cut {0,1,2,4,6,12,24,48} 24 2 26 4 (by decide +kernel)).trans (by decide +kernel)
theorem C106 : cash [(24,2,26),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F97
theorem T7_1153 : sieve roster 1 [(24,2,26),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C106 _) _) (by decide +kernel))
theorem F98 : fee56 {0,1,2,4,6,12,24,48} 24 24 11 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 11).trans (by decide +kernel)
theorem C107 : cash [(24,24,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F98
theorem T7_1157 : sieve roster 1 [(24,24,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C107 _) _) (by decide +kernel))
theorem F99 : fee56 {0,1,2,4,6,12,24,48} 24 24 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 13).trans (by decide +kernel)
theorem C108 : cash [(24,24,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F99
theorem T7_1158 : sieve roster 1 [(24,24,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C108 _) _) (by decide +kernel))
theorem F100 : fee56 {0,1,2,4,6,12,24,48} 24 24 14 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 14).trans (by decide +kernel)
theorem C109 : cash [(24,24,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F100
theorem T7_1159 : sieve roster 1 [(24,24,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C109 _) _) (by decide +kernel))
theorem F101 : fee56 {0,1,2,4,6,12,24,48} 24 24 15 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 15).trans (by decide +kernel)
theorem C110 : cash [(24,24,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F101
theorem T7_1160 : sieve roster 1 [(24,24,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C110 _) _) (by decide +kernel))
theorem F102 : fee56 {0,1,2,4,6,12,24,48} 24 24 16 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 16).trans (by decide +kernel)
theorem C111 : cash [(24,24,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F102
theorem T7_1161 : sieve roster 1 [(24,24,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C111 _) _) (by decide +kernel))
theorem F103 : fee56 {0,1,2,4,6,12,24,48} 24 24 17 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 17).trans (by decide +kernel)
theorem C112 : cash [(24,24,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F103
theorem T7_1162 : sieve roster 1 [(24,24,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C112 _) _) (by decide +kernel))
theorem F104 : fee56 {0,1,2,4,6,12,24,48} 24 24 18 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 18).trans (by decide +kernel)
theorem C113 : cash [(24,24,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F104
theorem T7_1163 : sieve roster 1 [(24,24,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C113 _) _) (by decide +kernel))
theorem F105 : fee56 {0,1,2,4,6,12,24,48} 24 24 19 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 19).trans (by decide +kernel)
theorem C114 : cash [(24,24,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F105
theorem T7_1164 : sieve roster 1 [(24,24,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C114 _) _) (by decide +kernel))
theorem F106 : fee56 {0,1,2,4,6,12,24,48} 24 24 20 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 20).trans (by decide +kernel)
theorem C115 : cash [(24,24,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F106
theorem T7_1165 : sieve roster 1 [(24,24,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C115 _) _) (by decide +kernel))
theorem F107 : fee56 {0,1,2,4,6,12,24,48} 24 24 21 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 21).trans (by decide +kernel)
theorem C116 : cash [(24,24,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F107
theorem T7_1166 : sieve roster 1 [(24,24,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C116 _) _) (by decide +kernel))
theorem F108 : fee56 {0,1,2,4,6,12,24,48} 24 24 22 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 22).trans (by decide +kernel)
theorem C117 : cash [(24,24,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F108
end GP79
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_1167 : sieve roster 1 [(24,24,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C117 _) _) (by decide +kernel))
theorem F109 : fee56 {0,1,2,4,6,12,24,48} 24 24 23 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 23).trans (by decide +kernel)
theorem C118 : cash [(24,24,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F109
theorem T7_1168 : sieve roster 1 [(24,24,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C118 _) _) (by decide +kernel))
theorem F110 : fee56 {0,1,2,4,6,12,24,48} 24 24 25 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 25).trans (by decide +kernel)
theorem C119 : cash [(24,24,25),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F110
theorem T7_1169 : sieve roster 1 [(24,24,25),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C119 _) _) (by decide +kernel))
theorem F111 : fee56 {0,1,2,4,6,12,24,48} 48 1 49 ≤ 5 := (cost_cut {0,1,2,4,6,12,24,48} 48 1 49 2 (by decide +kernel)).trans (by decide +kernel)
theorem C120 : cash [(48,1,49),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F111
theorem T7_1174 : sieve roster 1 [(48,1,49),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C120 _) _) (by decide +kernel))
theorem F112 : fee56 {0,1,2,4,6,12,24,48} 48 2 50 ≤ 6 := (cost_cut {0,1,2,4,6,12,24,48} 48 2 50 4 (by decide +kernel)).trans (by decide +kernel)
theorem C121 : cash [(48,2,50),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F112
theorem T7_1175 : sieve roster 1 [(48,2,50),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C121 _) _) (by decide +kernel))
theorem C122 : cash [(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C31 F13
theorem F113 : fee56 {0,1,2,4,6,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,6,12,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C123 : cash [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,16,24,32}) (by decide +kernel) C122 F113
theorem L8_241 : sieve roster 0 [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C123 (by decide +kernel)
theorem F114 : fee56 {0,1,2,4,6,12,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,6,12,16,24} 24 16 40).trans (by decide +kernel)
theorem C124 : cash [(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C31 F114
theorem F115 : fee56 {0,1,2,4,6,12,16,24,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,16,24,40} 40 16 56).trans (by decide +kernel)
theorem C125 : cash [(40,16,56),(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,16,24,40}) (by decide +kernel) C124 F115
theorem L8_243 : sieve roster 0 [(40,16,56),(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C125 (by decide +kernel)
theorem C126 : cash [(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem L8_245 : sieve roster 0 [(28,28,56),(28,24,52),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_246 : sieve roster 0 [(28,24,52),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_247 : sieve roster 0 [(28,28,17),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_248 : sieve roster 0 [(28,28,18),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_249 : sieve roster 0 [(28,28,19),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_250 : sieve roster 0 [(28,28,20),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_251 : sieve roster 0 [(28,28,21),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_252 : sieve roster 0 [(28,28,22),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_253 : sieve roster 0 [(28,28,23),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_254 : sieve roster 0 [(28,28,25),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_255 : sieve roster 0 [(28,28,26),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_256 : sieve roster 0 [(28,28,27),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_257 : sieve roster 0 [(28,28,29),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_258 : sieve roster 0 [(28,28,30),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_259 : sieve roster 0 [(28,28,31),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_260 : sieve roster 0 [(28,28,32),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_261 : sieve roster 0 [(28,28,33),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_262 : sieve roster 0 [(28,28,34),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_263 : sieve roster 0 [(28,28,35),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_264 : sieve roster 0 [(28,28,36),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_265 : sieve roster 0 [(28,28,37),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_266 : sieve roster 0 [(28,28,38),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_267 : sieve roster 0 [(28,28,39),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_268 : sieve roster 0 [(28,28,40),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_269 : sieve roster 0 [(28,28,41),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_270 : sieve roster 0 [(28,28,42),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_271 : sieve roster 0 [(28,28,43),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_272 : sieve roster 0 [(28,28,44),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_273 : sieve roster 0 [(28,28,45),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_274 : sieve roster 0 [(28,28,46),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_275 : sieve roster 0 [(28,28,47),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_276 : sieve roster 0 [(28,28,48),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_277 : sieve roster 0 [(28,28,52),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F116 : fee56 {0,1,2,4,6,12,24,36} 24 12 28 ≤ 8 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 28).trans (by decide +kernel)
theorem C127 : cash [(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F116
theorem F117 : fee56 {0,1,2,4,6,12,24,28,36} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,24,28,36} 28 28 56).trans (by decide +kernel)
theorem C128 : cash [(28,28,56),(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,24,28,36}) (by decide +kernel) C127 F117
theorem L8_279 : sieve roster 0 [(28,28,56),(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C128 (by decide +kernel)
theorem L8_280 : sieve roster 0 [(36,24,56),(36,24,60),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F118 : fee56 {0,1,2,4,6,12,24,48} 24 24 28 ≤ 8 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 28).trans (by decide +kernel)
theorem C129 : cash [(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F118
theorem F119 : fee56 {0,1,2,4,6,12,24,28,48} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,24,28,48} 28 28 56).trans (by decide +kernel)
theorem C130 : cash [(28,28,56),(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,24,28,48}) (by decide +kernel) C129 F119
theorem L8_281 : sieve roster 0 [(28,28,56),(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C130 (by decide +kernel)
theorem C131 : cash [(48,12,56),(48,12,60),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_282 : sieve roster 0 [(48,12,56),(48,12,60),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C131 (by decide +kernel)
theorem L8_283 : sieve roster 0 [(48,24,56),(48,24,72),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1004 : sieve roster 1 [(24,24,48),(6,6,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,48}) (ds:=[0,1,2,4,6,10,12,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1013 : sieve roster 1 [(24,16,40),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,40}) (ds:=[0,1,2,4,6,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1014 : sieve roster 1 [(24,24,48),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,48}) (ds:=[0,1,2,4,6,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1016 : sieve roster 1 [(18,18,36),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1018 : sieve roster 1 [(24,12,36),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1019 : sieve roster 1 [(24,18,42),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,42}) (ds:=[0,1,2,4,6,12,18,24,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1020 : sieve roster 1 [(24,24,48),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1030 : sieve roster 1 [(24,24,48),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,13,24,48}) (ds:=[0,1,2,4,6,12,13,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1035 : sieve roster 1 [(24,14,38),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,24,38}) (ds:=[0,1,2,4,6,12,14,24,38]) (mx:=38) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1036 : sieve roster 1 [(24,24,48),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,24,48}) (ds:=[0,1,2,4,6,12,14,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1038 : sieve roster 1 [(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,32}) (ds:=[0,1,2,4,6,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_241
theorem T7_1041 : sieve roster 1 [(24,12,36),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,36}) (ds:=[0,1,2,4,6,12,16,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1042 : sieve roster 1 [(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,40}) (ds:=[0,1,2,4,6,12,16,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_243
theorem T7_1043 : sieve roster 1 [(24,24,48),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,48}) (ds:=[0,1,2,4,6,12,16,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1044 : sieve roster 1 [(18,12,30),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,30}) (ds:=[0,1,2,4,6,12,18,24,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1045 : sieve roster 1 [(18,18,36),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1047 : sieve roster 1 [(24,6,30),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,30}) (ds:=[0,1,2,4,6,12,18,24,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1048 : sieve roster 1 [(24,12,36),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1049 : sieve roster 1 [(24,18,42),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,42}) (ds:=[0,1,2,4,6,12,18,24,42]) (mx:=42) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1050 : sieve roster 1 [(24,24,48),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1056 : sieve roster 1 [(26,26,52),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,26,52}) (ds:=[0,1,2,4,6,12,24,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1058 : sieve roster 1 [(24,24,48),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,48}) (ds:=[0,1,2,4,6,12,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
end GP79
end MF25.ChapterSix.Table56
end

-- SieveRow036.lean
section
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_1060 : sieve roster 1 [(28,12,40),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,40}) (ds:=[0,1,2,4,6,12,24,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1061 : sieve roster 1 [(28,24,52),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,52}) (ds:=[0,1,2,4,6,12,24,28,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_245
theorem T7_1062 : sieve roster 1 [(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,56}) (ds:=[0,1,2,4,6,12,24,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,24,52),(28,28,17),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,37),(28,28,38),(28,28,39),(28,28,40),(28,28,41),(28,28,42),(28,28,43),(28,28,44),(28,28,45),(28,28,46),(28,28,47),(28,28,48),(28,28,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_246
  · exact L8_247
  · exact L8_248
  · exact L8_249
  · exact L8_250
  · exact L8_251
  · exact L8_252
  · exact L8_253
  · exact L8_254
  · exact L8_255
  · exact L8_256
  · exact L8_257
  · exact L8_258
  · exact L8_259
  · exact L8_260
  · exact L8_261
  · exact L8_262
  · exact L8_263
  · exact L8_264
  · exact L8_265
  · exact L8_266
  · exact L8_267
  · exact L8_268
  · exact L8_269
  · exact L8_270
  · exact L8_271
  · exact L8_272
  · exact L8_273
  · exact L8_274
  · exact L8_275
  · exact L8_276
  · exact L8_277
theorem T7_1088 : sieve roster 1 [(24,12,36),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1089 : sieve roster 1 [(24,24,48),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,48}) (ds:=[0,1,2,4,6,12,24,30,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1091 : sieve roster 1 [(30,6,36),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1092 : sieve roster 1 [(30,12,42),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,42}) (ds:=[0,1,2,4,6,12,24,30,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1093 : sieve roster 1 [(30,24,54),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,54}) (ds:=[0,1,2,4,6,12,24,30,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1094 : sieve roster 1 [(30,30,60),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,60}) (ds:=[0,1,2,4,6,12,24,30,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1101 : sieve roster 1 [(12,12,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1108 : sieve roster 1 [(24,6,30),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1123 : sieve roster 1 [(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,36}) (ds:=[0,1,2,4,6,12,24,28,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_279
theorem T7_1125 : sieve roster 1 [(24,12,30),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1131 : sieve roster 1 [(24,24,48),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1133 : sieve roster 1 [(36,4,40),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,40}) (ds:=[0,1,2,4,6,12,24,36,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1134 : sieve roster 1 [(36,6,42),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,42}) (ds:=[0,1,2,4,6,12,24,36,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1135 : sieve roster 1 [(36,12,48),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1136 : sieve roster 1 [(36,24,60),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,60}) (ds:=[0,1,2,4,6,12,24,36,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_280
theorem T7_1137 : sieve roster 1 [(36,36,72),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,72}) (ds:=[0,1,2,4,6,12,24,36,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1140 : sieve roster 1 [(12,6,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1145 : sieve roster 1 [(12,12,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,48}) (ds:=[0,1,2,4,6,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1147 : sieve roster 1 [(12,12,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1154 : sieve roster 1 [(24,4,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,48}) (ds:=[0,1,2,4,6,12,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1155 : sieve roster 1 [(24,6,30),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,48}) (ds:=[0,1,2,4,6,12,24,30,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1156 : sieve roster 1 [(24,12,36),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1170 : sieve roster 1 [(24,24,26),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,26,48}) (ds:=[0,1,2,4,6,12,24,26,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1171 : sieve roster 1 [(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,48}) (ds:=[0,1,2,4,6,12,24,28,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_281
theorem T7_1172 : sieve roster 1 [(24,24,30),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,48}) (ds:=[0,1,2,4,6,12,24,30,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1173 : sieve roster 1 [(24,24,36),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1176 : sieve roster 1 [(48,4,52),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,52}) (ds:=[0,1,2,4,6,12,24,48,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1177 : sieve roster 1 [(48,6,54),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,54}) (ds:=[0,1,2,4,6,12,24,48,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1178 : sieve roster 1 [(48,12,60),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,60}) (ds:=[0,1,2,4,6,12,24,48,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_282
theorem T7_1179 : sieve roster 1 [(48,24,72),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,72}) (ds:=[0,1,2,4,6,12,24,48,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_283
theorem T7_1180 : sieve roster 1 [(48,48,96),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,96}) (ds:=[0,1,2,4,6,12,24,48,96]) (mx:=96) (k:=39) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_294 : sieve roster 2 [(6,6,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24}) (ds:=[0,1,2,4,6,10,12,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1003
  · exact T7_1004
theorem T6_298 : sieve roster 2 [(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24}) (ds:=[0,1,2,4,6,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1011
  · exact T7_1012
  · exact T7_1013
  · exact T7_1014
theorem T6_299 : sieve roster 2 [(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24}) (ds:=[0,1,2,4,6,12,18,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,30),(18,18,36),(24,6,30),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1015
  · exact T7_1016
  · exact T7_1017
  · exact T7_1018
  · exact T7_1019
  · exact T7_1020
theorem T6_303 : sieve roster 2 [(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,13,24}) (ds:=[0,1,2,4,6,12,13,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,6,30),(24,12,36),(24,13,37),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1027
  · exact T7_1028
  · exact T7_1029
  · exact T7_1030
theorem T6_304 : sieve roster 2 [(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,24}) (ds:=[0,1,2,4,6,12,14,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(24,4,28),(24,6,30),(24,12,36),(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1031
  · exact T7_1032
  · exact T7_1033
  · exact T7_1034
  · exact T7_1035
  · exact T7_1036
theorem T6_305 : sieve roster 2 [(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24}) (ds:=[0,1,2,4,6,12,16,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,4,28),(24,6,30),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1037
  · exact T7_1038
  · exact T7_1039
  · exact T7_1040
  · exact T7_1041
  · exact T7_1042
  · exact T7_1043
theorem T6_306 : sieve roster 2 [(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24}) (ds:=[0,1,2,4,6,12,18,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,30),(18,18,36),(24,4,28),(24,6,30),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1044
  · exact T7_1045
  · exact T7_1046
  · exact T7_1047
  · exact T7_1048
  · exact T7_1049
  · exact T7_1050
theorem T6_308 : sieve roster 2 [(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,26}) (ds:=[0,1,2,4,6,12,24,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48),(26,12,38),(26,24,50),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1053
  · exact T7_1054
  · exact T7_1055
  · exact T7_1056
theorem T6_309 : sieve roster 2 [(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28}) (ds:=[0,1,2,4,6,12,24,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48),(28,6,34),(28,12,40),(28,24,52),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1057
  · exact T7_1058
  · exact T7_1059
  · exact T7_1060
  · exact T7_1061
  · exact T7_1062
theorem T6_310 : sieve roster 2 [(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30}) (ds:=[0,1,2,4,6,12,24,30]) (mx:=30) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,6,14),(24,6,15),(24,6,16),(24,6,17),(24,6,18),(24,6,19),(24,6,20),(24,6,21),(24,6,22),(24,6,23),(24,6,25),(24,6,26),(24,6,27),(24,6,28),(24,6,29),(24,12,36),(24,24,48),(30,4,34),(30,6,36),(30,12,42),(30,24,54),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1063
  · exact T7_1064
  · exact T7_1065
  · exact T7_1066
  · exact T7_1067
  · exact T7_1068
  · exact T7_1069
  · exact T7_1070
  · exact T7_1071
  · exact T7_1072
  · exact T7_1073
  · exact T7_1074
  · exact T7_1075
  · exact T7_1076
  · exact T7_1077
  · exact T7_1078
  · exact T7_1079
  · exact T7_1080
  · exact T7_1081
  · exact T7_1082
  · exact T7_1083
  · exact T7_1084
  · exact T7_1085
  · exact T7_1086
  · exact T7_1087
  · exact T7_1088
  · exact T7_1089
  · exact T7_1090
  · exact T7_1091
  · exact T7_1092
  · exact T7_1093
  · exact T7_1094
end GP79
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T6_311 : sieve roster 2 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36}) (ds:=[0,1,2,4,6,12,24,36]) (mx:=36) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,6,18),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,4,28),(24,6,30),(24,12,13),(24,12,14),(24,12,15),(24,12,16),(24,12,17),(24,12,18),(24,12,19),(24,12,20),(24,12,21),(24,12,22),(24,12,23),(24,12,25),(24,12,26),(24,12,27),(24,12,28),(24,12,29),(24,12,30),(24,12,31),(24,12,32),(24,12,33),(24,12,34),(24,12,35),(24,24,48),(36,2,38),(36,4,40),(36,6,42),(36,12,48),(36,24,60),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1095
  · exact T7_1096
  · exact T7_1097
  · exact T7_1098
  · exact T7_1099
  · exact T7_1100
  · exact T7_1101
  · exact T7_1102
  · exact T7_1103
  · exact T7_1104
  · exact T7_1105
  · exact T7_1106
  · exact T7_1107
  · exact T7_1108
  · exact T7_1109
  · exact T7_1110
  · exact T7_1111
  · exact T7_1112
  · exact T7_1113
  · exact T7_1114
  · exact T7_1115
  · exact T7_1116
  · exact T7_1117
  · exact T7_1118
  · exact T7_1119
  · exact T7_1120
  · exact T7_1121
  · exact T7_1122
  · exact T7_1123
  · exact T7_1124
  · exact T7_1125
  · exact T7_1126
  · exact T7_1127
  · exact T7_1128
  · exact T7_1129
  · exact T7_1130
  · exact T7_1131
  · exact T7_1132
  · exact T7_1133
  · exact T7_1134
  · exact T7_1135
  · exact T7_1136
  · exact T7_1137
theorem T6_312 : sieve roster 2 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48}) (ds:=[0,1,2,4,6,12,24,48]) (mx:=48) (k:=27) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,11),(12,4,16),(12,6,18),(12,12,11),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,2,26),(24,4,28),(24,6,30),(24,12,36),(24,24,11),(24,24,13),(24,24,14),(24,24,15),(24,24,16),(24,24,17),(24,24,18),(24,24,19),(24,24,20),(24,24,21),(24,24,22),(24,24,23),(24,24,25),(24,24,26),(24,24,28),(24,24,30),(24,24,36),(48,1,49),(48,2,50),(48,4,52),(48,6,54),(48,12,60),(48,24,72),(48,48,96)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1138
  · exact T7_1139
  · exact T7_1140
  · exact T7_1141
  · exact T7_1142
  · exact T7_1143
  · exact T7_1144
  · exact T7_1145
  · exact T7_1146
  · exact T7_1147
  · exact T7_1148
  · exact T7_1149
  · exact T7_1150
  · exact T7_1151
  · exact T7_1152
  · exact T7_1153
  · exact T7_1154
  · exact T7_1155
  · exact T7_1156
  · exact T7_1157
  · exact T7_1158
  · exact T7_1159
  · exact T7_1160
  · exact T7_1161
  · exact T7_1162
  · exact T7_1163
  · exact T7_1164
  · exact T7_1165
  · exact T7_1166
  · exact T7_1167
  · exact T7_1168
  · exact T7_1169
  · exact T7_1170
  · exact T7_1171
  · exact T7_1172
  · exact T7_1173
  · exact T7_1174
  · exact T7_1175
  · exact T7_1176
  · exact T7_1177
  · exact T7_1178
  · exact T7_1179
  · exact T7_1180
theorem T5_79 : sieve roster 3 [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24}) (ds:=[0,1,2,4,6,12,24]) (mx:=24) (k:=17) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,4,10),(6,6,9),(6,6,10),(6,6,11),(12,1,13),(12,2,14),(12,4,16),(12,6,18),(12,12,9),(12,12,10),(12,12,11),(12,12,13),(12,12,14),(12,12,16),(12,12,18),(24,1,25),(24,2,26),(24,4,28),(24,6,30),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_292
  · exact T6_293
  · exact T6_294
  · exact T6_295
  · exact T6_296
  · exact T6_297
  · exact T6_298
  · exact T6_299
  · exact T6_300
  · exact T6_301
  · exact T6_302
  · exact T6_303
  · exact T6_304
  · exact T6_305
  · exact T6_306
  · exact T6_307
  · exact T6_308
  · exact T6_309
  · exact T6_310
  · exact T6_311
  · exact T6_312
theorem row5_79 : sieve roster 3 [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_79
end GP79
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_130 : sieve roster 3 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP130.row5_130
theorem row5_145 : sieve roster 3 [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP145.row5_145
theorem row5_148 : sieve roster 3 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP148.row5_148
theorem row5_79 : sieve roster 3 [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP79.row5_79
#print axioms row5_79
end MF25.ChapterSix.Table56
end
