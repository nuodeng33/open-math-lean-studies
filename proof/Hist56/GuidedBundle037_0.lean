module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- GuidedBundle037_0.lean
section
namespace MF25.ChapterSix.Table56
namespace GP131
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 17 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12,24} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8,12,24} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F0
theorem T6_545 : sieve roster 2 [(8,2,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,8,12,24} 12 1 13 ≤ 3 := (cost_cut {0,1,2,4,8,12,24} 12 1 13 2 (by decide +kernel)).trans (by decide +kernel)
theorem C2 : cash [(12,1,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F1
theorem T6_550 : sieve roster 2 [(12,1,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,24} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,8,12,24} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(12,2,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F2
theorem F3 : fee56 {0,1,2,4,8,12,14,24} 24 14 38 ≤ 11 := (cost_basic {0,1,2,4,8,12,14,24} 24 14 38).trans (by decide +kernel)
theorem C4 : cash [(24,14,38),(12,2,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,24}) (by decide +kernel) C3 F3
theorem T7_1949 : sieve roster 1 [(24,14,38),(12,2,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,12,24} 12 12 10 ≤ 4 := (cost_forced {0,1,2,4,8,12,24} 12 12 10).trans (by decide +kernel)
theorem C5 : cash [(12,12,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F4
theorem F5 : fee56 {0,1,2,4,8,10,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,8,10,12,24} 24 12 36).trans (by decide +kernel)
theorem C6 : cash [(24,12,36),(12,12,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,24}) (by decide +kernel) C5 F5
theorem T7_1962 : sieve roster 1 [(24,12,36),(12,12,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,12,24} 12 12 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,24} 12 12 11).trans (by decide +kernel)
theorem C7 : cash [(12,12,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F6
theorem F7 : fee56 {0,1,2,4,8,11,12,24} 24 11 35 ≤ 10 := (cost_basic {0,1,2,4,8,11,12,24} 24 11 35).trans (by decide +kernel)
theorem C8 : cash [(24,11,35),(12,12,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,11,12,24}) (by decide +kernel) C7 F7
theorem T7_1964 : sieve roster 1 [(24,11,35),(12,12,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,11,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,8,11,12,24} 24 12 36).trans (by decide +kernel)
theorem C9 : cash [(24,12,36),(12,12,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,11,12,24}) (by decide +kernel) C7 F8
theorem T7_1965 : sieve roster 1 [(24,12,36),(12,12,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,24} 12 12 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,24} 12 12 13).trans (by decide +kernel)
theorem C10 : cash [(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F9
theorem F10 : fee56 {0,1,2,4,8,12,13,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,12,13,24} 24 8 32).trans (by decide +kernel)
theorem C11 : cash [(24,8,32),(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,13,24}) (by decide +kernel) C10 F10
theorem T7_1967 : sieve roster 1 [(24,8,32),(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,12,13,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,4,8,12,13,24} 24 12 36).trans (by decide +kernel)
theorem C12 : cash [(24,12,36),(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,13,24}) (by decide +kernel) C10 F11
theorem T7_1968 : sieve roster 1 [(24,12,36),(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,24} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,8,12,24} 12 12 14).trans (by decide +kernel)
theorem C13 : cash [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F12
theorem F13 : fee56 {0,1,2,4,8,12,14,24} 24 4 28 ≤ 8 := (cost_basic {0,1,2,4,8,12,14,24} 24 4 28).trans (by decide +kernel)
theorem C14 : cash [(24,4,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,14,24}) (by decide +kernel) C13 F13
theorem T7_1972 : sieve roster 1 [(24,4,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,12,14,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,12,14,24} 24 8 32).trans (by decide +kernel)
theorem C15 : cash [(24,8,32),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,24}) (by decide +kernel) C13 F14
theorem T7_1973 : sieve roster 1 [(24,8,32),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,12,24} 12 12 15 ≤ 6 := (cost_forced {0,1,2,4,8,12,24} 12 12 15).trans (by decide +kernel)
theorem C16 : cash [(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F15
theorem F16 : fee56 {0,1,2,4,8,12,15,24} 24 4 28 ≤ 8 := (cost_basic {0,1,2,4,8,12,15,24} 24 4 28).trans (by decide +kernel)
theorem C17 : cash [(24,4,28),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,15,24}) (by decide +kernel) C16 F16
theorem T7_1978 : sieve roster 1 [(24,4,28),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,12,15,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,12,15,24} 24 8 32).trans (by decide +kernel)
theorem C18 : cash [(24,8,32),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,15,24}) (by decide +kernel) C16 F17
theorem T7_1979 : sieve roster 1 [(24,8,32),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,12,24} 12 12 16 ≤ 7 := (cost_forced {0,1,2,4,8,12,24} 12 12 16).trans (by decide +kernel)
theorem C19 : cash [(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F18
theorem F19 : fee56 {0,1,2,4,8,12,16,24} 24 4 28 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,24} 24 4 28).trans (by decide +kernel)
theorem C20 : cash [(24,4,28),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C19 F19
theorem T7_1985 : sieve roster 1 [(24,4,28),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,12,24} 24 1 25 ≤ 4 := (cost_cut {0,1,2,4,8,12,24} 24 1 25 2 (by decide +kernel)).trans (by decide +kernel)
theorem C21 : cash [(24,1,25),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F20
theorem F21 : fee56 {0,1,2,4,8,12,24,25} 25 24 49 ≤ 11 := (cost_basic {0,1,2,4,8,12,24,25} 25 24 49).trans (by decide +kernel)
theorem C22 : cash [(25,24,49),(24,1,25),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,25}) (by decide +kernel) C21 F21
theorem T7_1998 : sieve roster 1 [(25,24,49),(24,1,25),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,12,24} 24 2 26 ≤ 5 := (cost_cut {0,1,2,4,8,12,24} 24 2 26 4 (by decide +kernel)).trans (by decide +kernel)
theorem C23 : cash [(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,24}) (by decide +kernel) C0 F22
theorem F23 : fee56 {0,1,2,4,8,12,24,26} 24 24 48 ≤ 10 := (cost_basic {0,1,2,4,8,12,24,26} 24 24 48).trans (by decide +kernel)
theorem C24 : cash [(24,24,48),(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,26}) (by decide +kernel) C23 F23
theorem T7_2000 : sieve roster 1 [(24,24,48),(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,12,24,26} 26 12 38 ≤ 10 := (cost_basic {0,1,2,4,8,12,24,26} 26 12 38).trans (by decide +kernel)
theorem C25 : cash [(26,12,38),(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,26}) (by decide +kernel) C23 F24
theorem T7_2001 : sieve roster 1 [(26,12,38),(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem C26 : cash [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F25 : fee56 {0,1,2,4,8,12,24,32} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,8,12,24,32} 12 12 14).trans (by decide +kernel)
theorem C27 : cash [(12,12,14),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F25
theorem T7_2010 : sieve roster 1 [(12,12,14),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,12,24,32} 12 12 15 ≤ 6 := (cost_forced {0,1,2,4,8,12,24,32} 12 12 15).trans (by decide +kernel)
theorem C28 : cash [(12,12,15),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F26
theorem T7_2011 : sieve roster 1 [(12,12,15),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,12,24,32} 12 12 16 ≤ 7 := (cost_forced {0,1,2,4,8,12,24,32} 12 12 16).trans (by decide +kernel)
theorem C29 : cash [(12,12,16),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F27
theorem T7_2012 : sieve roster 1 [(12,12,16),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,12,24,32} 12 12 17 ≤ 7 := (cost_forced {0,1,2,4,8,12,24,32} 12 12 17).trans (by decide +kernel)
theorem C30 : cash [(12,12,17),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F28
theorem T7_2013 : sieve roster 1 [(12,12,17),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,12,24,32} 12 12 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,24,32} 12 12 18).trans (by decide +kernel)
theorem C31 : cash [(12,12,18),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F29
theorem T7_2014 : sieve roster 1 [(12,12,18),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,12,24,32} 12 12 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,24,32} 12 12 19).trans (by decide +kernel)
theorem C32 : cash [(12,12,19),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F30
theorem T7_2015 : sieve roster 1 [(12,12,19),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem B0 : gpK [(12,12,21),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 21 [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2017 : sieve roster 1 [(12,12,21),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(12,12,22),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 22 [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2018 : sieve roster 1 [(12,12,22),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(12,12,23),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 23 [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2019 : sieve roster 1 [(12,12,23),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem F31 : fee56 {0,1,2,4,8,12,24,32} 24 8 14 ≤ 3 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 14).trans (by decide +kernel)
theorem C33 : cash [(24,8,14),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F31
theorem T7_2020 : sieve roster 1 [(24,8,14),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,12,24,32} 24 8 15 ≤ 3 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 15).trans (by decide +kernel)
theorem C34 : cash [(24,8,15),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F32
theorem T7_2021 : sieve roster 1 [(24,8,15),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,12,24,32} 24 8 16 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 16).trans (by decide +kernel)
theorem C35 : cash [(24,8,16),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F33
theorem T7_2022 : sieve roster 1 [(24,8,16),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,12,24,32} 24 8 17 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 17).trans (by decide +kernel)
theorem C36 : cash [(24,8,17),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F34
theorem T7_2023 : sieve roster 1 [(24,8,17),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,12,24,32} 24 8 18 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 18).trans (by decide +kernel)
theorem C37 : cash [(24,8,18),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F35
theorem T7_2024 : sieve roster 1 [(24,8,18),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,8,12,24,32} 24 8 19 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 19).trans (by decide +kernel)
theorem C38 : cash [(24,8,19),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F36
theorem T7_2025 : sieve roster 1 [(24,8,19),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,12,24,32} 24 8 20 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 20).trans (by decide +kernel)
theorem C39 : cash [(24,8,20),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F37
theorem T7_2026 : sieve roster 1 [(24,8,20),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,8,12,24,32} 24 8 21 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 21).trans (by decide +kernel)
theorem C40 : cash [(24,8,21),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F38
theorem T7_2027 : sieve roster 1 [(24,8,21),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,8,12,24,32} 24 8 22 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 22).trans (by decide +kernel)
theorem C41 : cash [(24,8,22),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F39
theorem T7_2028 : sieve roster 1 [(24,8,22),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,8,12,24,32} 24 8 23 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 23).trans (by decide +kernel)
theorem C42 : cash [(24,8,23),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F40
theorem T7_2029 : sieve roster 1 [(24,8,23),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,8,12,24,32} 24 8 25 ≤ 6 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 25).trans (by decide +kernel)
theorem C43 : cash [(24,8,25),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F41
theorem T7_2030 : sieve roster 1 [(24,8,25),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,4,8,12,24,32} 24 8 26 ≤ 7 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 26).trans (by decide +kernel)
theorem C44 : cash [(24,8,26),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F42
theorem T7_2031 : sieve roster 1 [(24,8,26),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,8,12,24,32} 24 8 27 ≤ 7 := (cost_forced {0,1,2,4,8,12,24,32} 24 8 27).trans (by decide +kernel)
theorem C45 : cash [(24,8,27),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,32}) (by decide +kernel) C26 F43
theorem T7_2032 : sieve roster 1 [(24,8,27),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem B3 : gpK [(24,8,29),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 8 29 [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2034 : sieve roster 1 [(24,8,29),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem B4 : gpK [(24,8,30),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 8 30 [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2035 : sieve roster 1 [(24,8,30),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem B5 : gpK [(24,8,31),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 8 31 [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2036 : sieve roster 1 [(24,8,31),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem C46 : cash [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F44 : fee56 {0,1,2,4,8,12,24,36} 12 12 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,36} 12 12 13).trans (by decide +kernel)
theorem C47 : cash [(12,12,13),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F44
theorem T7_2045 : sieve roster 1 [(12,12,13),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F45 : fee56 {0,1,2,4,8,12,24,36} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,8,12,24,36} 12 12 14).trans (by decide +kernel)
theorem C48 : cash [(12,12,14),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F45
theorem T7_2046 : sieve roster 1 [(12,12,14),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,8,12,24,36} 12 12 15 ≤ 6 := (cost_forced {0,1,2,4,8,12,24,36} 12 12 15).trans (by decide +kernel)
theorem C49 : cash [(12,12,15),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F46
theorem T7_2047 : sieve roster 1 [(12,12,15),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem B6 : gpK [(12,12,17),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 17 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2049 : sieve roster 1 [(12,12,17),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem B7 : gpK [(12,12,18),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 18 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2050 : sieve roster 1 [(12,12,18),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B7
theorem B8 : gpK [(12,12,19),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 19 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2051 : sieve roster 1 [(12,12,19),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B8
theorem B9 : gpK [(12,12,21),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 21 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2053 : sieve roster 1 [(12,12,21),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B9
theorem B10 : gpK [(12,12,22),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 22 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2054 : sieve roster 1 [(12,12,22),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B10
theorem B11 : gpK [(12,12,23),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 23 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2055 : sieve roster 1 [(12,12,23),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B11
theorem F47 : fee56 {0,1,2,4,8,12,24,36} 24 12 13 ≤ 2 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 13).trans (by decide +kernel)
theorem C50 : cash [(24,12,13),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F47
theorem T7_2058 : sieve roster 1 [(24,12,13),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,8,12,24,36} 24 12 14 ≤ 3 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 14).trans (by decide +kernel)
theorem C51 : cash [(24,12,14),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F48
theorem T7_2059 : sieve roster 1 [(24,12,14),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,8,12,24,36} 24 12 15 ≤ 3 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 15).trans (by decide +kernel)
theorem C52 : cash [(24,12,15),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F49
theorem T7_2060 : sieve roster 1 [(24,12,15),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,8,12,24,36} 24 12 16 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 16).trans (by decide +kernel)
theorem C53 : cash [(24,12,16),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F50
theorem T7_2061 : sieve roster 1 [(24,12,16),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,8,12,24,36} 24 12 17 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 17).trans (by decide +kernel)
theorem C54 : cash [(24,12,17),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F51
theorem T7_2062 : sieve roster 1 [(24,12,17),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F52 : fee56 {0,1,2,4,8,12,24,36} 24 12 18 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 18).trans (by decide +kernel)
theorem C55 : cash [(24,12,18),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F52
theorem T7_2063 : sieve roster 1 [(24,12,18),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F53 : fee56 {0,1,2,4,8,12,24,36} 24 12 19 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 19).trans (by decide +kernel)
theorem C56 : cash [(24,12,19),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F53
theorem T7_2064 : sieve roster 1 [(24,12,19),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F54 : fee56 {0,1,2,4,8,12,24,36} 24 12 20 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 20).trans (by decide +kernel)
theorem C57 : cash [(24,12,20),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F54
theorem T7_2065 : sieve roster 1 [(24,12,20),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F55 : fee56 {0,1,2,4,8,12,24,36} 24 12 21 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 21).trans (by decide +kernel)
theorem C58 : cash [(24,12,21),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F55
theorem T7_2066 : sieve roster 1 [(24,12,21),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem F56 : fee56 {0,1,2,4,8,12,24,36} 24 12 22 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 22).trans (by decide +kernel)
theorem C59 : cash [(24,12,22),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F56
theorem T7_2067 : sieve roster 1 [(24,12,22),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F57 : fee56 {0,1,2,4,8,12,24,36} 24 12 23 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 23).trans (by decide +kernel)
theorem C60 : cash [(24,12,23),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F57
theorem T7_2068 : sieve roster 1 [(24,12,23),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem F58 : fee56 {0,1,2,4,8,12,24,36} 24 12 25 ≤ 6 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 25).trans (by decide +kernel)
theorem C61 : cash [(24,12,25),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F58
theorem T7_2069 : sieve roster 1 [(24,12,25),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C61 _) _) (by decide +kernel))
theorem B12 : gpK [(24,12,27),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 27 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2071 : sieve roster 1 [(24,12,27),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B12
theorem B13 : gpK [(24,12,29),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 29 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2073 : sieve roster 1 [(24,12,29),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B13
theorem B14 : gpK [(24,12,30),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 30 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2074 : sieve roster 1 [(24,12,30),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B14
theorem B15 : gpK [(24,12,31),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 31 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2075 : sieve roster 1 [(24,12,31),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B15
theorem B16 : gpK [(24,12,33),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 33 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2077 : sieve roster 1 [(24,12,33),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B16
theorem B17 : gpK [(24,12,34),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 34 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2078 : sieve roster 1 [(24,12,34),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B17
theorem B18 : gpK [(24,12,35),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 35 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2079 : sieve roster 1 [(24,12,35),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B18
theorem F59 : fee56 {0,1,2,4,8,12,24,36} 36 2 38 ≤ 6 := (cost_cut {0,1,2,4,8,12,24,36} 36 2 38 4 (by decide +kernel)).trans (by decide +kernel)
theorem C62 : cash [(36,2,38),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F59
theorem T7_2081 : sieve roster 1 [(36,2,38),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C62 _) _) (by decide +kernel))
theorem C63 : cash [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 27 := (tab_basic _).trans (by decide +kernel)
theorem F60 : fee56 {0,1,2,4,8,12,24,48} 12 12 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,24,48} 12 12 11).trans (by decide +kernel)
theorem C64 : cash [(12,12,11),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F60
theorem T7_2090 : sieve roster 1 [(12,12,11),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C64 _) _) (by decide +kernel))
theorem F61 : fee56 {0,1,2,4,8,12,24,48} 12 12 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 12 12 13).trans (by decide +kernel)
theorem C65 : cash [(12,12,13),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F61
theorem T7_2091 : sieve roster 1 [(12,12,13),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C65 _) _) (by decide +kernel))
theorem B19 : gpK [(12,12,17),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 17 [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2095 : sieve roster 1 [(12,12,17),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B19
theorem B20 : gpK [(12,12,18),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 18 [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2096 : sieve roster 1 [(12,12,18),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B20
theorem B21 : gpK [(12,12,19),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 19 [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2097 : sieve roster 1 [(12,12,19),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B21
theorem B22 : gpK [(12,12,21),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 21 [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2099 : sieve roster 1 [(12,12,21),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B22
theorem B23 : gpK [(12,12,22),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 22 [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2100 : sieve roster 1 [(12,12,22),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B23
theorem B24 : gpK [(12,12,23),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 23 [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2101 : sieve roster 1 [(12,12,23),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B24
theorem F62 : fee56 {0,1,2,4,8,12,24,48} 24 2 26 ≤ 5 := (cost_cut {0,1,2,4,8,12,24,48} 24 2 26 4 (by decide +kernel)).trans (by decide +kernel)
theorem C66 : cash [(24,2,26),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F62
theorem T7_2102 : sieve roster 1 [(24,2,26),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C66 _) _) (by decide +kernel))
theorem F63 : fee56 {0,1,2,4,8,12,24,48} 24 24 11 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 11).trans (by decide +kernel)
theorem C67 : cash [(24,24,11),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F63
theorem T7_2106 : sieve roster 1 [(24,24,11),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C67 _) _) (by decide +kernel))
theorem F64 : fee56 {0,1,2,4,8,12,24,48} 24 24 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 13).trans (by decide +kernel)
theorem C68 : cash [(24,24,13),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F64
theorem T7_2107 : sieve roster 1 [(24,24,13),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C68 _) _) (by decide +kernel))
theorem F65 : fee56 {0,1,2,4,8,12,24,48} 24 24 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 14).trans (by decide +kernel)
theorem C69 : cash [(24,24,14),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F65
theorem T7_2108 : sieve roster 1 [(24,24,14),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C69 _) _) (by decide +kernel))
theorem F66 : fee56 {0,1,2,4,8,12,24,48} 24 24 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 15).trans (by decide +kernel)
theorem C70 : cash [(24,24,15),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F66
theorem T7_2109 : sieve roster 1 [(24,24,15),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C70 _) _) (by decide +kernel))
theorem F67 : fee56 {0,1,2,4,8,12,24,48} 24 24 16 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 16).trans (by decide +kernel)
theorem C71 : cash [(24,24,16),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F67
theorem T7_2110 : sieve roster 1 [(24,24,16),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C71 _) _) (by decide +kernel))
theorem F68 : fee56 {0,1,2,4,8,12,24,48} 24 24 17 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 17).trans (by decide +kernel)
theorem C72 : cash [(24,24,17),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F68
theorem T7_2111 : sieve roster 1 [(24,24,17),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C72 _) _) (by decide +kernel))
theorem F69 : fee56 {0,1,2,4,8,12,24,48} 24 24 18 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 18).trans (by decide +kernel)
theorem C73 : cash [(24,24,18),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F69
theorem T7_2112 : sieve roster 1 [(24,24,18),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C73 _) _) (by decide +kernel))
theorem F70 : fee56 {0,1,2,4,8,12,24,48} 24 24 19 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 19).trans (by decide +kernel)
theorem C74 : cash [(24,24,19),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F70
theorem T7_2113 : sieve roster 1 [(24,24,19),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C74 _) _) (by decide +kernel))
theorem F71 : fee56 {0,1,2,4,8,12,24,48} 24 24 20 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 20).trans (by decide +kernel)
theorem C75 : cash [(24,24,20),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F71
theorem T7_2114 : sieve roster 1 [(24,24,20),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C75 _) _) (by decide +kernel))
theorem F72 : fee56 {0,1,2,4,8,12,24,48} 24 24 21 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 21).trans (by decide +kernel)
theorem C76 : cash [(24,24,21),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F72
theorem T7_2115 : sieve roster 1 [(24,24,21),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C76 _) _) (by decide +kernel))
theorem F73 : fee56 {0,1,2,4,8,12,24,48} 24 24 22 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 22).trans (by decide +kernel)
theorem C77 : cash [(24,24,22),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F73
theorem T7_2116 : sieve roster 1 [(24,24,22),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C77 _) _) (by decide +kernel))
theorem F74 : fee56 {0,1,2,4,8,12,24,48} 24 24 23 ≤ 5 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 23).trans (by decide +kernel)
theorem C78 : cash [(24,24,23),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F74
theorem T7_2117 : sieve roster 1 [(24,24,23),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C78 _) _) (by decide +kernel))
theorem F75 : fee56 {0,1,2,4,8,12,24,48} 48 1 49 ≤ 5 := (cost_cut {0,1,2,4,8,12,24,48} 48 1 49 2 (by decide +kernel)).trans (by decide +kernel)
theorem C79 : cash [(48,1,49),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F75
theorem T7_2123 : sieve roster 1 [(48,1,49),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C79 _) _) (by decide +kernel))
theorem L8_559 : sieve roster 0 [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F76 : fee56 {0,1,2,4,8,12,14,24} 24 24 48 ≤ 12 := (cost_basic {0,1,2,4,8,12,14,24} 24 24 48).trans (by decide +kernel)
theorem C80 : cash [(24,24,48),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,12,14,24}) (by decide +kernel) C13 F76
theorem F77 : fee56 {0,1,2,4,8,12,14,24,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,14,24,48} 48 8 56).trans (by decide +kernel)
theorem C81 : cash [(48,8,56),(24,24,48),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,12,14,24,48}) (by decide +kernel) C80 F77
theorem L8_562 : sieve roster 0 [(48,8,56),(24,24,48),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C81 (by decide +kernel)
theorem F78 : fee56 {0,1,2,4,8,12,15,24} 24 24 48 ≤ 12 := (cost_basic {0,1,2,4,8,12,15,24} 24 24 48).trans (by decide +kernel)
theorem C82 : cash [(24,24,48),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,12,15,24}) (by decide +kernel) C16 F78
theorem F79 : fee56 {0,1,2,4,8,12,15,24,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,15,24,48} 48 8 56).trans (by decide +kernel)
theorem C83 : cash [(48,8,56),(24,24,48),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,12,15,24,48}) (by decide +kernel) C82 F79
theorem L8_565 : sieve roster 0 [(48,8,56),(24,24,48),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C83 (by decide +kernel)
theorem L8_566 : sieve roster 0 [(28,28,56),(16,12,28),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
end GP131
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP131
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem L8_567 : sieve roster 0 [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F80 : fee56 {0,1,2,4,8,12,16,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,24} 24 8 32).trans (by decide +kernel)
theorem C84 : cash [(24,8,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C19 F80
theorem F81 : fee56 {0,1,2,4,8,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C85 : cash [(32,24,56),(24,8,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C84 F81
theorem L8_569 : sieve roster 0 [(32,24,56),(24,8,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C85 (by decide +kernel)
theorem L8_570 : sieve roster 0 [(40,16,56),(24,16,40),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F82 : fee56 {0,1,2,4,8,12,16,24} 24 24 48 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,24} 24 24 48).trans (by decide +kernel)
theorem C86 : cash [(24,24,48),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 36 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C19 F82
theorem F83 : fee56 {0,1,2,4,8,12,16,24,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,24,48} 48 8 56).trans (by decide +kernel)
theorem C87 : cash [(48,8,56),(24,24,48),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,48}) (by decide +kernel) C86 F83
theorem L8_571 : sieve roster 0 [(48,8,56),(24,24,48),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C87 (by decide +kernel)
theorem L8_572 : sieve roster 0 [(28,28,56),(20,8,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_573 : sieve roster 0 [(32,24,56),(20,12,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_574 : sieve roster 0 [(28,28,56),(24,4,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_575 : sieve roster 0 [(32,24,56),(24,8,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_576 : sieve roster 0 [(36,20,56),(24,12,36),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_577 : sieve roster 0 [(44,12,56),(24,20,44),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_578 : sieve roster 0 [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem C88 : cash [(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem L8_579 : sieve roster 0 [(28,28,56),(28,24,52),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_580 : sieve roster 0 [(28,24,52),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_581 : sieve roster 0 [(28,28,17),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_582 : sieve roster 0 [(28,28,18),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_583 : sieve roster 0 [(28,28,19),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_584 : sieve roster 0 [(28,28,20),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_585 : sieve roster 0 [(28,28,21),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_586 : sieve roster 0 [(28,28,22),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_587 : sieve roster 0 [(28,28,23),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_588 : sieve roster 0 [(28,28,25),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_589 : sieve roster 0 [(28,28,26),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_590 : sieve roster 0 [(28,28,27),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_591 : sieve roster 0 [(28,28,29),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_592 : sieve roster 0 [(28,28,30),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_593 : sieve roster 0 [(28,28,31),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_594 : sieve roster 0 [(28,28,32),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_595 : sieve roster 0 [(28,28,33),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_596 : sieve roster 0 [(28,28,34),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_597 : sieve roster 0 [(28,28,35),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_598 : sieve roster 0 [(28,28,36),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_599 : sieve roster 0 [(28,28,37),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_600 : sieve roster 0 [(28,28,38),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_601 : sieve roster 0 [(28,28,39),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_602 : sieve roster 0 [(28,28,40),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_603 : sieve roster 0 [(28,28,41),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_604 : sieve roster 0 [(28,28,42),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_605 : sieve roster 0 [(28,28,43),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_606 : sieve roster 0 [(28,28,44),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_607 : sieve roster 0 [(28,28,45),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_608 : sieve roster 0 [(28,28,46),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_609 : sieve roster 0 [(28,28,47),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_610 : sieve roster 0 [(28,28,48),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_611 : sieve roster 0 [(28,28,52),(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_612 : sieve roster 0 [(32,24,17),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_613 : sieve roster 0 [(32,24,18),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_614 : sieve roster 0 [(32,24,19),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_615 : sieve roster 0 [(32,24,20),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_616 : sieve roster 0 [(32,24,21),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_617 : sieve roster 0 [(32,24,22),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_618 : sieve roster 0 [(32,24,23),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_619 : sieve roster 0 [(32,24,25),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_620 : sieve roster 0 [(32,24,26),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_621 : sieve roster 0 [(32,24,27),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_622 : sieve roster 0 [(32,24,28),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_623 : sieve roster 0 [(32,24,29),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_624 : sieve roster 0 [(32,24,30),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_625 : sieve roster 0 [(32,24,31),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_626 : sieve roster 0 [(32,24,33),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_627 : sieve roster 0 [(32,24,34),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_628 : sieve roster 0 [(32,24,35),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_629 : sieve roster 0 [(32,24,36),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_630 : sieve roster 0 [(32,24,37),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_631 : sieve roster 0 [(32,24,38),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_632 : sieve roster 0 [(32,24,39),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_633 : sieve roster 0 [(32,24,40),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_634 : sieve roster 0 [(32,24,41),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_635 : sieve roster 0 [(32,24,42),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_636 : sieve roster 0 [(32,24,43),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_637 : sieve roster 0 [(32,24,44),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_638 : sieve roster 0 [(32,24,45),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_639 : sieve roster 0 [(32,24,46),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_640 : sieve roster 0 [(32,24,47),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_641 : sieve roster 0 [(32,24,48),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_642 : sieve roster 0 [(32,24,49),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_643 : sieve roster 0 [(32,24,50),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_644 : sieve roster 0 [(32,24,51),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_645 : sieve roster 0 [(32,24,52),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_646 : sieve roster 0 [(32,24,53),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_647 : sieve roster 0 [(32,24,54),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_648 : sieve roster 0 [(32,24,55),(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_649 : sieve roster 0 [(32,24,56),(32,32,64),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_650 : sieve roster 0 [(32,32,56),(32,32,64),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F84 : fee56 {0,1,2,4,8,12,24,36} 24 12 28 ≤ 8 := (cost_forced {0,1,2,4,8,12,24,36} 24 12 28).trans (by decide +kernel)
theorem C89 : cash [(24,12,28),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,24,36}) (by decide +kernel) C46 F84
theorem F85 : fee56 {0,1,2,4,8,12,24,28,36} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,24,28,36} 28 28 56).trans (by decide +kernel)
theorem C90 : cash [(28,28,56),(24,12,28),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,24,28,36}) (by decide +kernel) C89 F85
theorem L8_652 : sieve roster 0 [(28,28,56),(24,12,28),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C90 (by decide +kernel)
theorem L8_653 : sieve roster 0 [(36,24,56),(36,24,60),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F86 : fee56 {0,1,2,4,8,12,24,48} 24 24 25 ≤ 6 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 25).trans (by decide +kernel)
theorem C91 : cash [(24,24,25),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F86
theorem F87 : fee56 {0,1,2,4,8,12,24,25,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,24,25,48} 48 8 56).trans (by decide +kernel)
theorem C92 : cash [(48,8,56),(24,24,25),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 43 := tab_cons (D:={0,1,2,4,8,12,24,25,48}) (by decide +kernel) C91 F87
theorem L8_662 : sieve roster 0 [(48,8,56),(24,24,25),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C92 (by decide +kernel)
theorem F88 : fee56 {0,1,2,4,8,12,24,48} 24 24 26 ≤ 7 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 26).trans (by decide +kernel)
theorem C93 : cash [(24,24,26),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F88
theorem F89 : fee56 {0,1,2,4,8,12,24,26,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,24,26,48} 48 8 56).trans (by decide +kernel)
theorem C94 : cash [(48,8,56),(24,24,26),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 44 := tab_cons (D:={0,1,2,4,8,12,24,26,48}) (by decide +kernel) C93 F89
theorem L8_663 : sieve roster 0 [(48,8,56),(24,24,26),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C94 (by decide +kernel)
theorem L8_664 : sieve roster 0 [(28,28,56),(24,24,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F90 : fee56 {0,1,2,4,8,12,24,48} 24 24 28 ≤ 8 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 28).trans (by decide +kernel)
theorem C95 : cash [(24,24,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F90
theorem F91 : fee56 {0,1,2,4,8,12,24,28,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,24,28,48} 48 8 56).trans (by decide +kernel)
theorem C96 : cash [(48,8,56),(24,24,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,12,24,28,48}) (by decide +kernel) C95 F91
theorem L8_665 : sieve roster 0 [(48,8,56),(24,24,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C96 (by decide +kernel)
theorem L8_666 : sieve roster 0 [(32,24,56),(24,24,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F92 : fee56 {0,1,2,4,8,12,24,48} 24 24 32 ≤ 9 := (cost_forced {0,1,2,4,8,12,24,48} 24 24 32).trans (by decide +kernel)
theorem C97 : cash [(24,24,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 36 := tab_cons (D:={0,1,2,4,8,12,24,48}) (by decide +kernel) C63 F92
theorem F93 : fee56 {0,1,2,4,8,12,24,32,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,24,32,48} 48 8 56).trans (by decide +kernel)
theorem C98 : cash [(48,8,56),(24,24,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,24,32,48}) (by decide +kernel) C97 F93
theorem L8_667 : sieve roster 0 [(48,8,56),(24,24,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C98 (by decide +kernel)
theorem L8_668 : sieve roster 0 [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem C99 : cash [(48,12,56),(48,12,60),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_669 : sieve roster 0 [(48,12,56),(48,12,60),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C99 (by decide +kernel)
theorem C100 : cash [(48,8,56),(48,24,72),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_670 : sieve roster 0 [(48,8,56),(48,24,72),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C100 (by decide +kernel)
theorem L8_671 : sieve roster 0 [(48,24,56),(48,24,72),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_672 : sieve roster 0 [(48,8,56),(48,48,96),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_673 : sieve roster 0 [(48,48,56),(48,48,96),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1939 : sieve roster 1 [(24,24,48),(8,4,9),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24,48}) (ds:=[0,1,2,4,8,9,12,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1940 : sieve roster 1 [(24,12,36),(8,4,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,36}) (ds:=[0,1,2,4,8,10,12,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1941 : sieve roster 1 [(24,24,48),(8,4,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,48}) (ds:=[0,1,2,4,8,10,12,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1942 : sieve roster 1 [(24,12,36),(8,4,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,24,36}) (ds:=[0,1,2,4,8,11,12,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1943 : sieve roster 1 [(24,24,48),(8,4,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,24,48}) (ds:=[0,1,2,4,8,11,12,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1944 : sieve roster 1 [(16,16,32),(8,8,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1945 : sieve roster 1 [(24,12,36),(8,8,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1946 : sieve roster 1 [(24,16,40),(8,8,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1947 : sieve roster 1 [(24,24,48),(8,8,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1950 : sieve roster 1 [(24,24,48),(12,2,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24,48}) (ds:=[0,1,2,4,8,12,14,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1951 : sieve roster 1 [(16,16,32),(12,4,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1952 : sieve roster 1 [(24,12,36),(12,4,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1953 : sieve roster 1 [(24,16,40),(12,4,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1954 : sieve roster 1 [(24,24,48),(12,4,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1955 : sieve roster 1 [(20,12,32),(12,8,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1956 : sieve roster 1 [(20,20,40),(12,8,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1957 : sieve roster 1 [(24,8,32),(12,8,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1958 : sieve roster 1 [(24,12,36),(12,8,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,36}) (ds:=[0,1,2,4,8,12,20,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1959 : sieve roster 1 [(24,20,44),(12,8,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,44}) (ds:=[0,1,2,4,8,12,20,24,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1960 : sieve roster 1 [(24,24,48),(12,8,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,48}) (ds:=[0,1,2,4,8,12,20,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1961 : sieve roster 1 [(24,24,48),(12,12,9),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24,48}) (ds:=[0,1,2,4,8,9,12,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1963 : sieve roster 1 [(24,24,48),(12,12,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,48}) (ds:=[0,1,2,4,8,10,12,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1966 : sieve roster 1 [(24,24,48),(12,12,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,24,48}) (ds:=[0,1,2,4,8,11,12,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1969 : sieve roster 1 [(24,13,37),(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,24,37}) (ds:=[0,1,2,4,8,12,13,24,37]) (mx:=37) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1970 : sieve roster 1 [(24,24,48),(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,24,48}) (ds:=[0,1,2,4,8,12,13,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1971 : sieve roster 1 [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24,28}) (ds:=[0,1,2,4,8,12,14,24,28]) (mx:=28) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_559
theorem T7_1974 : sieve roster 1 [(24,12,36),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24,36}) (ds:=[0,1,2,4,8,12,14,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1975 : sieve roster 1 [(24,14,38),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24,38}) (ds:=[0,1,2,4,8,12,14,24,38]) (mx:=38) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1976 : sieve roster 1 [(24,24,48),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24,48}) (ds:=[0,1,2,4,8,12,14,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_562
theorem T7_1977 : sieve roster 1 [(15,15,30),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,24,30}) (ds:=[0,1,2,4,8,12,15,24,30]) (mx:=30) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1980 : sieve roster 1 [(24,12,36),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,24,36}) (ds:=[0,1,2,4,8,12,15,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1981 : sieve roster 1 [(24,15,39),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,24,39}) (ds:=[0,1,2,4,8,12,15,24,39]) (mx:=39) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1982 : sieve roster 1 [(24,24,48),(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,24,48}) (ds:=[0,1,2,4,8,12,15,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_565
theorem T7_1983 : sieve roster 1 [(16,12,28),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,28}) (ds:=[0,1,2,4,8,12,16,24,28]) (mx:=28) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_566
theorem T7_1984 : sieve roster 1 [(16,16,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_567
theorem T7_1986 : sieve roster 1 [(24,8,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_569
theorem T7_1987 : sieve roster 1 [(24,12,36),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1988 : sieve roster 1 [(24,16,40),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_570
theorem T7_1989 : sieve roster 1 [(24,24,48),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_571
theorem T7_1990 : sieve roster 1 [(20,8,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,28}) (ds:=[0,1,2,4,8,12,20,24,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_572
theorem T7_1991 : sieve roster 1 [(20,12,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_573
theorem T7_1992 : sieve roster 1 [(20,20,40),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1993 : sieve roster 1 [(24,4,28),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,28}) (ds:=[0,1,2,4,8,12,20,24,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_574
theorem T7_1994 : sieve roster 1 [(24,8,32),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_575
theorem T7_1995 : sieve roster 1 [(24,12,36),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,36}) (ds:=[0,1,2,4,8,12,20,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_576
theorem T7_1996 : sieve roster 1 [(24,20,44),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,44}) (ds:=[0,1,2,4,8,12,20,24,44]) (mx:=44) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_577
theorem T7_1997 : sieve roster 1 [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,48}) (ds:=[0,1,2,4,8,12,20,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_578
theorem T7_1999 : sieve roster 1 [(25,25,50),(24,1,25),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,25,50}) (ds:=[0,1,2,4,8,12,24,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2002 : sieve roster 1 [(26,24,50),(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,26,50}) (ds:=[0,1,2,4,8,12,24,26,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2003 : sieve roster 1 [(26,26,52),(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,26,52}) (ds:=[0,1,2,4,8,12,24,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2004 : sieve roster 1 [(24,12,36),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,36}) (ds:=[0,1,2,4,8,12,24,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2005 : sieve roster 1 [(24,24,48),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,48}) (ds:=[0,1,2,4,8,12,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2006 : sieve roster 1 [(28,8,36),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,36}) (ds:=[0,1,2,4,8,12,24,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2007 : sieve roster 1 [(28,12,40),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,40}) (ds:=[0,1,2,4,8,12,24,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2008 : sieve roster 1 [(28,24,52),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,52}) (ds:=[0,1,2,4,8,12,24,28,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_579
theorem T7_2009 : sieve roster 1 [(28,28,56),(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,56}) (ds:=[0,1,2,4,8,12,24,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,24,52),(28,28,17),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,37),(28,28,38),(28,28,39),(28,28,40),(28,28,41),(28,28,42),(28,28,43),(28,28,44),(28,28,45),(28,28,46),(28,28,47),(28,28,48),(28,28,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_580
  · exact L8_581
  · exact L8_582
  · exact L8_583
  · exact L8_584
  · exact L8_585
  · exact L8_586
  · exact L8_587
  · exact L8_588
  · exact L8_589
  · exact L8_590
  · exact L8_591
  · exact L8_592
  · exact L8_593
  · exact L8_594
  · exact L8_595
  · exact L8_596
  · exact L8_597
  · exact L8_598
  · exact L8_599
  · exact L8_600
  · exact L8_601
  · exact L8_602
  · exact L8_603
  · exact L8_604
  · exact L8_605
  · exact L8_606
  · exact L8_607
  · exact L8_608
  · exact L8_609
  · exact L8_610
  · exact L8_611
theorem T7_2016 : sieve roster 1 [(12,12,20),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,32}) (ds:=[0,1,2,4,8,12,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2033 : sieve roster 1 [(24,8,28),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,32}) (ds:=[0,1,2,4,8,12,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2037 : sieve roster 1 [(24,12,36),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,36}) (ds:=[0,1,2,4,8,12,24,32,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2038 : sieve roster 1 [(24,24,48),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,48}) (ds:=[0,1,2,4,8,12,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2039 : sieve roster 1 [(32,4,36),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,36}) (ds:=[0,1,2,4,8,12,24,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2040 : sieve roster 1 [(32,8,40),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,40}) (ds:=[0,1,2,4,8,12,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2041 : sieve roster 1 [(32,12,44),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,44}) (ds:=[0,1,2,4,8,12,24,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2042 : sieve roster 1 [(32,24,56),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,56}) (ds:=[0,1,2,4,8,12,24,32,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,17),(32,24,18),(32,24,19),(32,24,20),(32,24,21),(32,24,22),(32,24,23),(32,24,25),(32,24,26),(32,24,27),(32,24,28),(32,24,29),(32,24,30),(32,24,31),(32,24,33),(32,24,34),(32,24,35),(32,24,36),(32,24,37),(32,24,38),(32,24,39),(32,24,40),(32,24,41),(32,24,42),(32,24,43),(32,24,44),(32,24,45),(32,24,46),(32,24,47),(32,24,48),(32,24,49),(32,24,50),(32,24,51),(32,24,52),(32,24,53),(32,24,54),(32,24,55)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_612
  · exact L8_613
  · exact L8_614
  · exact L8_615
  · exact L8_616
  · exact L8_617
  · exact L8_618
  · exact L8_619
  · exact L8_620
  · exact L8_621
  · exact L8_622
  · exact L8_623
  · exact L8_624
  · exact L8_625
  · exact L8_626
  · exact L8_627
  · exact L8_628
  · exact L8_629
  · exact L8_630
  · exact L8_631
  · exact L8_632
  · exact L8_633
  · exact L8_634
  · exact L8_635
  · exact L8_636
  · exact L8_637
  · exact L8_638
  · exact L8_639
  · exact L8_640
  · exact L8_641
  · exact L8_642
  · exact L8_643
  · exact L8_644
  · exact L8_645
  · exact L8_646
  · exact L8_647
  · exact L8_648
theorem T7_2043 : sieve roster 1 [(32,32,64),(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,64}) (ds:=[0,1,2,4,8,12,24,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_649
  · exact L8_650
theorem T7_2044 : sieve roster 1 [(12,8,20),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,36}) (ds:=[0,1,2,4,8,12,20,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2048 : sieve roster 1 [(12,12,16),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
end GP131
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP131
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2052 : sieve roster 1 [(12,12,20),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,36}) (ds:=[0,1,2,4,8,12,20,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2056 : sieve roster 1 [(24,4,28),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,36}) (ds:=[0,1,2,4,8,12,24,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2057 : sieve roster 1 [(24,8,32),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,36}) (ds:=[0,1,2,4,8,12,24,32,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2070 : sieve roster 1 [(24,12,26),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,26,36}) (ds:=[0,1,2,4,8,12,24,26,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2072 : sieve roster 1 [(24,12,28),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,36}) (ds:=[0,1,2,4,8,12,24,28,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_652
theorem T7_2076 : sieve roster 1 [(24,12,32),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,36}) (ds:=[0,1,2,4,8,12,24,32,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2080 : sieve roster 1 [(24,24,48),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,48}) (ds:=[0,1,2,4,8,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2082 : sieve roster 1 [(36,4,40),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,40}) (ds:=[0,1,2,4,8,12,24,36,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2083 : sieve roster 1 [(36,8,44),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,44}) (ds:=[0,1,2,4,8,12,24,36,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2084 : sieve roster 1 [(36,12,48),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,48}) (ds:=[0,1,2,4,8,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2085 : sieve roster 1 [(36,24,60),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,60}) (ds:=[0,1,2,4,8,12,24,36,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_653
theorem T7_2086 : sieve roster 1 [(36,36,72),(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,72}) (ds:=[0,1,2,4,8,12,24,36,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2087 : sieve roster 1 [(8,8,16),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2088 : sieve roster 1 [(12,4,16),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2089 : sieve roster 1 [(12,8,20),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,48}) (ds:=[0,1,2,4,8,12,20,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2092 : sieve roster 1 [(12,12,14),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24,48}) (ds:=[0,1,2,4,8,12,14,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2093 : sieve roster 1 [(12,12,15),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,24,48}) (ds:=[0,1,2,4,8,12,15,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2094 : sieve roster 1 [(12,12,16),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2098 : sieve roster 1 [(12,12,20),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,48}) (ds:=[0,1,2,4,8,12,20,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2103 : sieve roster 1 [(24,4,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,48}) (ds:=[0,1,2,4,8,12,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2104 : sieve roster 1 [(24,8,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,48}) (ds:=[0,1,2,4,8,12,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2105 : sieve roster 1 [(24,12,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,48}) (ds:=[0,1,2,4,8,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2118 : sieve roster 1 [(24,24,25),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,25,48}) (ds:=[0,1,2,4,8,12,24,25,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_662
theorem T7_2119 : sieve roster 1 [(24,24,26),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,26,48}) (ds:=[0,1,2,4,8,12,24,26,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_663
theorem T7_2120 : sieve roster 1 [(24,24,28),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28,48}) (ds:=[0,1,2,4,8,12,24,28,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_664
  · exact L8_665
theorem T7_2121 : sieve roster 1 [(24,24,32),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32,48}) (ds:=[0,1,2,4,8,12,24,32,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_666
  · exact L8_667
theorem T7_2122 : sieve roster 1 [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36,48}) (ds:=[0,1,2,4,8,12,24,36,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_668
theorem T7_2124 : sieve roster 1 [(48,2,50),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,48,50}) (ds:=[0,1,2,4,8,12,24,48,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2125 : sieve roster 1 [(48,4,52),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,48,52}) (ds:=[0,1,2,4,8,12,24,48,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2126 : sieve roster 1 [(48,8,56),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,48,56}) (ds:=[0,1,2,4,8,12,24,48,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2127 : sieve roster 1 [(48,12,60),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,48,60}) (ds:=[0,1,2,4,8,12,24,48,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_669
theorem T7_2128 : sieve roster 1 [(48,24,72),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,48,72}) (ds:=[0,1,2,4,8,12,24,48,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56),(48,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_670
  · exact L8_671
theorem T7_2129 : sieve roster 1 [(48,48,96),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,48,96}) (ds:=[0,1,2,4,8,12,24,48,96]) (mx:=96) (k:=39) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56),(48,48,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_672
  · exact L8_673
theorem T6_546 : sieve roster 2 [(8,4,9),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24}) (ds:=[0,1,2,4,8,9,12,24]) (mx:=24) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1939
theorem T6_547 : sieve roster 2 [(8,4,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24}) (ds:=[0,1,2,4,8,10,12,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1940
  · exact T7_1941
theorem T6_548 : sieve roster 2 [(8,4,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,24}) (ds:=[0,1,2,4,8,11,12,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1942
  · exact T7_1943
theorem T6_549 : sieve roster 2 [(8,8,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1944
  · exact T7_1945
  · exact T7_1946
  · exact T7_1947
theorem T6_551 : sieve roster 2 [(12,2,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24}) (ds:=[0,1,2,4,8,12,14,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1949
  · exact T7_1950
theorem T6_552 : sieve roster 2 [(12,4,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1951
  · exact T7_1952
  · exact T7_1953
  · exact T7_1954
theorem T6_553 : sieve roster 2 [(12,8,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24}) (ds:=[0,1,2,4,8,12,20,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40),(24,8,32),(24,12,36),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1955
  · exact T7_1956
  · exact T7_1957
  · exact T7_1958
  · exact T7_1959
  · exact T7_1960
theorem T6_554 : sieve roster 2 [(12,12,9),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24}) (ds:=[0,1,2,4,8,9,12,24]) (mx:=24) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1961
theorem T6_555 : sieve roster 2 [(12,12,10),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24}) (ds:=[0,1,2,4,8,10,12,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1962
  · exact T7_1963
theorem T6_556 : sieve roster 2 [(12,12,11),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,24}) (ds:=[0,1,2,4,8,11,12,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,11,35),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1964
  · exact T7_1965
  · exact T7_1966
theorem T6_557 : sieve roster 2 [(12,12,13),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,24}) (ds:=[0,1,2,4,8,12,13,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,8,32),(24,12,36),(24,13,37),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1967
  · exact T7_1968
  · exact T7_1969
  · exact T7_1970
theorem T6_558 : sieve roster 2 [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24}) (ds:=[0,1,2,4,8,12,14,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(24,4,28),(24,8,32),(24,12,36),(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1971
  · exact T7_1972
  · exact T7_1973
  · exact T7_1974
  · exact T7_1975
  · exact T7_1976
theorem T6_559 : sieve roster 2 [(12,12,15),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,24}) (ds:=[0,1,2,4,8,12,15,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30),(24,4,28),(24,8,32),(24,12,36),(24,15,39),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1977
  · exact T7_1978
  · exact T7_1979
  · exact T7_1980
  · exact T7_1981
  · exact T7_1982
theorem T6_560 : sieve roster 2 [(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,4,28),(24,8,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1983
  · exact T7_1984
  · exact T7_1985
  · exact T7_1986
  · exact T7_1987
  · exact T7_1988
  · exact T7_1989
theorem T6_561 : sieve roster 2 [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24}) (ds:=[0,1,2,4,8,12,20,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,8,28),(20,12,32),(20,20,40),(24,4,28),(24,8,32),(24,12,36),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1990
  · exact T7_1991
  · exact T7_1992
  · exact T7_1993
  · exact T7_1994
  · exact T7_1995
  · exact T7_1996
  · exact T7_1997
theorem T6_562 : sieve roster 2 [(24,1,25),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,25}) (ds:=[0,1,2,4,8,12,24,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,24,49),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1998
  · exact T7_1999
theorem T6_563 : sieve roster 2 [(24,2,26),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,26}) (ds:=[0,1,2,4,8,12,24,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48),(26,12,38),(26,24,50),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2000
  · exact T7_2001
  · exact T7_2002
  · exact T7_2003
theorem T6_564 : sieve roster 2 [(24,4,28),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,28}) (ds:=[0,1,2,4,8,12,24,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48),(28,8,36),(28,12,40),(28,24,52),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2004
  · exact T7_2005
  · exact T7_2006
  · exact T7_2007
  · exact T7_2008
  · exact T7_2009
theorem T6_565 : sieve roster 2 [(24,8,32),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,32}) (ds:=[0,1,2,4,8,12,24,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,8,14),(24,8,15),(24,8,16),(24,8,17),(24,8,18),(24,8,19),(24,8,20),(24,8,21),(24,8,22),(24,8,23),(24,8,25),(24,8,26),(24,8,27),(24,8,28),(24,8,29),(24,8,30),(24,8,31),(24,12,36),(24,24,48),(32,4,36),(32,8,40),(32,12,44),(32,24,56),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2010
  · exact T7_2011
  · exact T7_2012
  · exact T7_2013
  · exact T7_2014
  · exact T7_2015
  · exact T7_2016
  · exact T7_2017
  · exact T7_2018
  · exact T7_2019
  · exact T7_2020
  · exact T7_2021
  · exact T7_2022
  · exact T7_2023
  · exact T7_2024
  · exact T7_2025
  · exact T7_2026
  · exact T7_2027
  · exact T7_2028
  · exact T7_2029
  · exact T7_2030
  · exact T7_2031
  · exact T7_2032
  · exact T7_2033
  · exact T7_2034
  · exact T7_2035
  · exact T7_2036
  · exact T7_2037
  · exact T7_2038
  · exact T7_2039
  · exact T7_2040
  · exact T7_2041
  · exact T7_2042
  · exact T7_2043
theorem T6_566 : sieve roster 2 [(24,12,36),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,36}) (ds:=[0,1,2,4,8,12,24,36]) (mx:=36) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,8,20),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,4,28),(24,8,32),(24,12,13),(24,12,14),(24,12,15),(24,12,16),(24,12,17),(24,12,18),(24,12,19),(24,12,20),(24,12,21),(24,12,22),(24,12,23),(24,12,25),(24,12,26),(24,12,27),(24,12,28),(24,12,29),(24,12,30),(24,12,31),(24,12,32),(24,12,33),(24,12,34),(24,12,35),(24,24,48),(36,2,38),(36,4,40),(36,8,44),(36,12,48),(36,24,60),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2044
  · exact T7_2045
  · exact T7_2046
  · exact T7_2047
  · exact T7_2048
  · exact T7_2049
  · exact T7_2050
  · exact T7_2051
  · exact T7_2052
  · exact T7_2053
  · exact T7_2054
  · exact T7_2055
  · exact T7_2056
  · exact T7_2057
  · exact T7_2058
  · exact T7_2059
  · exact T7_2060
  · exact T7_2061
  · exact T7_2062
  · exact T7_2063
  · exact T7_2064
  · exact T7_2065
  · exact T7_2066
  · exact T7_2067
  · exact T7_2068
  · exact T7_2069
  · exact T7_2070
  · exact T7_2071
  · exact T7_2072
  · exact T7_2073
  · exact T7_2074
  · exact T7_2075
  · exact T7_2076
  · exact T7_2077
  · exact T7_2078
  · exact T7_2079
  · exact T7_2080
  · exact T7_2081
  · exact T7_2082
  · exact T7_2083
  · exact T7_2084
  · exact T7_2085
  · exact T7_2086
theorem T6_567 : sieve roster 2 [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24,48}) (ds:=[0,1,2,4,8,12,24,48]) (mx:=48) (k:=27) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16),(12,4,16),(12,8,20),(12,12,11),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,2,26),(24,4,28),(24,8,32),(24,12,36),(24,24,11),(24,24,13),(24,24,14),(24,24,15),(24,24,16),(24,24,17),(24,24,18),(24,24,19),(24,24,20),(24,24,21),(24,24,22),(24,24,23),(24,24,25),(24,24,26),(24,24,28),(24,24,32),(24,24,36),(48,1,49),(48,2,50),(48,4,52),(48,8,56),(48,12,60),(48,24,72),(48,48,96)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2087
  · exact T7_2088
  · exact T7_2089
  · exact T7_2090
  · exact T7_2091
  · exact T7_2092
  · exact T7_2093
  · exact T7_2094
  · exact T7_2095
  · exact T7_2096
  · exact T7_2097
  · exact T7_2098
  · exact T7_2099
  · exact T7_2100
  · exact T7_2101
  · exact T7_2102
  · exact T7_2103
  · exact T7_2104
  · exact T7_2105
  · exact T7_2106
  · exact T7_2107
  · exact T7_2108
  · exact T7_2109
  · exact T7_2110
  · exact T7_2111
  · exact T7_2112
  · exact T7_2113
  · exact T7_2114
  · exact T7_2115
  · exact T7_2116
  · exact T7_2117
  · exact T7_2118
  · exact T7_2119
  · exact T7_2120
  · exact T7_2121
  · exact T7_2122
  · exact T7_2123
  · exact T7_2124
  · exact T7_2125
  · exact T7_2126
  · exact T7_2127
  · exact T7_2128
  · exact T7_2129
theorem T5_131 : sieve roster 3 [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,24}) (ds:=[0,1,2,4,8,12,24]) (mx:=24) (k:=17) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,2,10),(8,4,9),(8,4,10),(8,4,11),(8,8,16),(12,1,13),(12,2,14),(12,4,16),(12,8,20),(12,12,9),(12,12,10),(12,12,11),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,20),(24,1,25),(24,2,26),(24,4,28),(24,8,32),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_545
  · exact T6_546
  · exact T6_547
  · exact T6_548
  · exact T6_549
  · exact T6_550
  · exact T6_551
  · exact T6_552
  · exact T6_553
  · exact T6_554
  · exact T6_555
  · exact T6_556
  · exact T6_557
  · exact T6_558
  · exact T6_559
  · exact T6_560
  · exact T6_561
  · exact T6_562
  · exact T6_563
  · exact T6_564
  · exact T6_565
  · exact T6_566
  · exact T6_567
theorem row5_131 : sieve roster 3 [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_131
end GP131
end MF25.ChapterSix.Table56
end
