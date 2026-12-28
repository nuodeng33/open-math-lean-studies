module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- Guided150.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
private theorem B0 : gpK [(4,4,7),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 4 4 7 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_728 : sieve roster 2 [(4,4,7),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
private theorem C0 : cash [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 18 := (tab_basic _).trans (by decide +kernel)
private theorem F0 : fee56 {0,1,2,4,8,16,32} 8 1 9 ≤ 2 := (cost_cut {0,1,2,4,8,16,32} 8 1 9 2 (by decide +kernel)).trans (by decide +kernel)
private theorem C1 : cash [(8,1,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F0
private theorem T6_729 : sieve roster 2 [(8,1,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
private theorem B1 : gpK [(8,8,7),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 7 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_732 : sieve roster 2 [(8,8,7),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B1
private theorem B2 : gpK [(8,8,11),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 11 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_735 : sieve roster 2 [(8,8,11),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B2
private theorem B3 : gpK [(8,8,13),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 13 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_737 : sieve roster 2 [(8,8,13),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B3
private theorem B4 : gpK [(8,8,14),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 14 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_738 : sieve roster 2 [(8,8,14),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B4
private theorem B5 : gpK [(8,8,15),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 15 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_739 : sieve roster 2 [(8,8,15),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B5
private theorem F1 : fee56 {0,1,2,4,8,16,32} 16 16 7 ≤ 2 := (cost_packed {0,1,2,4,8,16,32} 16 16 7 0 (by decide +kernel)).trans (by decide +kernel)
private theorem C2 : cash [(16,16,7),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F1
private theorem T6_744 : sieve roster 2 [(16,16,7),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
private theorem B6 : gpK [(16,16,11),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 11 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_747 : sieve roster 2 [(16,16,11),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B6
private theorem B7 : gpK [(16,16,13),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 13 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_749 : sieve roster 2 [(16,16,13),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B7
private theorem B8 : gpK [(16,16,14),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 14 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_750 : sieve roster 2 [(16,16,14),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B8
private theorem B9 : gpK [(16,16,15),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 15 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T6_751 : sieve roster 2 [(16,16,15),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B9
private theorem F2 : fee56 {0,1,2,4,8,16,32} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8,16,32} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
private theorem C3 : cash [(8,2,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F2
private theorem F3 : fee56 {0,1,2,4,8,10,16,32} 32 16 48 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,32} 32 16 48).trans (by decide +kernel)
private theorem C4 : cash [(32,16,48),(8,2,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C3 F3
private theorem T7_2922 : sieve roster 1 [(32,16,48),(8,2,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
private theorem C5 : cash [(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
private theorem F4 : fee56 {0,1,2,4,8,12,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 17).trans (by decide +kernel)
private theorem C6 : cash [(16,16,17),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F4
private theorem T7_2924 : sieve roster 1 [(16,16,17),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
private theorem F5 : fee56 {0,1,2,4,8,12,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 18).trans (by decide +kernel)
private theorem C7 : cash [(16,16,18),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F5
private theorem T7_2925 : sieve roster 1 [(16,16,18),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
private theorem F6 : fee56 {0,1,2,4,8,12,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 19).trans (by decide +kernel)
private theorem C8 : cash [(16,16,19),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F6
private theorem T7_2926 : sieve roster 1 [(16,16,19),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
private theorem F7 : fee56 {0,1,2,4,8,12,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 20).trans (by decide +kernel)
private theorem C9 : cash [(16,16,20),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F7
private theorem T7_2927 : sieve roster 1 [(16,16,20),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
private theorem F8 : fee56 {0,1,2,4,8,12,16,32} 16 16 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 21).trans (by decide +kernel)
private theorem C10 : cash [(16,16,21),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F8
private theorem T7_2928 : sieve roster 1 [(16,16,21),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
private theorem F9 : fee56 {0,1,2,4,8,12,16,32} 16 16 22 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 22).trans (by decide +kernel)
private theorem C11 : cash [(16,16,22),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F9
private theorem T7_2929 : sieve roster 1 [(16,16,22),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
private theorem F10 : fee56 {0,1,2,4,8,12,16,32} 16 16 23 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 23).trans (by decide +kernel)
private theorem C12 : cash [(16,16,23),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F10
private theorem T7_2930 : sieve roster 1 [(16,16,23),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
private theorem F11 : fee56 {0,1,2,4,8,12,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 24).trans (by decide +kernel)
private theorem C13 : cash [(16,16,24),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C5 F11
private theorem T7_2931 : sieve roster 1 [(16,16,24),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
private theorem C14 : cash [(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
private theorem F12 : fee56 {0,1,2,4,8,10,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 17).trans (by decide +kernel)
private theorem C15 : cash [(16,16,17),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C14 F12
private theorem T7_2939 : sieve roster 1 [(16,16,17),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
private theorem F13 : fee56 {0,1,2,4,8,10,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 18).trans (by decide +kernel)
private theorem C16 : cash [(16,16,18),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C14 F13
private theorem T7_2940 : sieve roster 1 [(16,16,18),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
private theorem F14 : fee56 {0,1,2,4,8,10,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 19).trans (by decide +kernel)
private theorem C17 : cash [(16,16,19),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C14 F14
private theorem T7_2941 : sieve roster 1 [(16,16,19),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
private theorem F15 : fee56 {0,1,2,4,8,10,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 20).trans (by decide +kernel)
private theorem C18 : cash [(16,16,20),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C14 F15
private theorem T7_2942 : sieve roster 1 [(16,16,20),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
private theorem F16 : fee56 {0,1,2,4,8,10,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 24).trans (by decide +kernel)
private theorem C19 : cash [(16,16,24),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C14 F16
private theorem T7_2943 : sieve roster 1 [(16,16,24),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
private theorem C20 : cash [(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
private theorem F17 : fee56 {0,1,2,4,8,12,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 15).trans (by decide +kernel)
private theorem C21 : cash [(16,16,15),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F17
private theorem T7_2963 : sieve roster 1 [(16,16,15),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
private theorem C22 : cash [(16,16,17),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F4
private theorem T7_2964 : sieve roster 1 [(16,16,17),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
private theorem C23 : cash [(16,16,18),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F5
private theorem T7_2965 : sieve roster 1 [(16,16,18),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
private theorem C24 : cash [(16,16,19),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F6
private theorem T7_2966 : sieve roster 1 [(16,16,19),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
private theorem C25 : cash [(16,16,20),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F7
private theorem T7_2967 : sieve roster 1 [(16,16,20),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
private theorem C26 : cash [(16,16,21),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F8
private theorem T7_2968 : sieve roster 1 [(16,16,21),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
private theorem C27 : cash [(16,16,22),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F9
private theorem T7_2969 : sieve roster 1 [(16,16,22),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
private theorem C28 : cash [(16,16,23),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F10
private theorem T7_2970 : sieve roster 1 [(16,16,23),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
private theorem F18 : fee56 {0,1,2,4,8,16,32} 16 1 17 ≤ 3 := (cost_cut {0,1,2,4,8,16,32} 16 1 17 2 (by decide +kernel)).trans (by decide +kernel)
private theorem C29 : cash [(16,1,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F18
private theorem F19 : fee56 {0,1,2,4,8,16,17,32} 32 17 49 ≤ 11 := (cost_basic {0,1,2,4,8,16,17,32} 32 17 49).trans (by decide +kernel)
private theorem C30 : cash [(32,17,49),(16,1,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C29 F19
private theorem T7_3034 : sieve roster 1 [(32,17,49),(16,1,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
private theorem F20 : fee56 {0,1,2,4,8,16,32} 16 2 18 ≤ 4 := (cost_cut {0,1,2,4,8,16,32} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
private theorem C31 : cash [(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F20
private theorem F21 : fee56 {0,1,2,4,8,16,18,32} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,16,18,32} 18 18 36).trans (by decide +kernel)
private theorem C32 : cash [(18,18,36),(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C31 F21
private theorem T7_3036 : sieve roster 1 [(18,18,36),(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
private theorem F22 : fee56 {0,1,2,4,8,16,18,32} 32 16 48 ≤ 10 := (cost_basic {0,1,2,4,8,16,18,32} 32 16 48).trans (by decide +kernel)
private theorem C33 : cash [(32,16,48),(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C31 F22
private theorem T7_3037 : sieve roster 1 [(32,16,48),(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
private theorem C34 : cash [(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
private theorem F23 : fee56 {0,1,2,4,8,16,24,32} 16 16 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 13).trans (by decide +kernel)
private theorem C35 : cash [(16,16,13),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F23
private theorem T7_3046 : sieve roster 1 [(16,16,13),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
private theorem F24 : fee56 {0,1,2,4,8,16,24,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 14).trans (by decide +kernel)
private theorem C36 : cash [(16,16,14),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F24
private theorem T7_3047 : sieve roster 1 [(16,16,14),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
private theorem F25 : fee56 {0,1,2,4,8,16,24,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 15).trans (by decide +kernel)
private theorem C37 : cash [(16,16,15),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F25
private theorem T7_3048 : sieve roster 1 [(16,16,15),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
private theorem F26 : fee56 {0,1,2,4,8,16,24,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 17).trans (by decide +kernel)
private theorem C38 : cash [(16,16,17),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F26
private theorem T7_3049 : sieve roster 1 [(16,16,17),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
private theorem F27 : fee56 {0,1,2,4,8,16,24,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 18).trans (by decide +kernel)
private theorem C39 : cash [(16,16,18),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F27
private theorem T7_3050 : sieve roster 1 [(16,16,18),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
private theorem F28 : fee56 {0,1,2,4,8,16,24,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 19).trans (by decide +kernel)
private theorem C40 : cash [(16,16,19),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F28
private theorem T7_3051 : sieve roster 1 [(16,16,19),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
private theorem F29 : fee56 {0,1,2,4,8,16,24,32} 24 8 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 13).trans (by decide +kernel)
private theorem C41 : cash [(24,8,13),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F29
private theorem T7_3063 : sieve roster 1 [(24,8,13),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
private theorem F30 : fee56 {0,1,2,4,8,16,24,32} 24 8 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 14).trans (by decide +kernel)
private theorem C42 : cash [(24,8,14),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F30
private theorem T7_3064 : sieve roster 1 [(24,8,14),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
private theorem F31 : fee56 {0,1,2,4,8,16,24,32} 24 8 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 15).trans (by decide +kernel)
private theorem C43 : cash [(24,8,15),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F31
private theorem T7_3065 : sieve roster 1 [(24,8,15),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
private theorem F32 : fee56 {0,1,2,4,8,16,24,32} 24 8 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 17).trans (by decide +kernel)
private theorem C44 : cash [(24,8,17),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F32
private theorem T7_3066 : sieve roster 1 [(24,8,17),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
private theorem F33 : fee56 {0,1,2,4,8,16,24,32} 24 8 18 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 18).trans (by decide +kernel)
private theorem C45 : cash [(24,8,18),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F33
private theorem T7_3067 : sieve roster 1 [(24,8,18),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
private theorem F34 : fee56 {0,1,2,4,8,16,24,32} 24 8 19 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 19).trans (by decide +kernel)
private theorem C46 : cash [(24,8,19),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F34
private theorem T7_3068 : sieve roster 1 [(24,8,19),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
private theorem F35 : fee56 {0,1,2,4,8,16,24,32} 24 8 20 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 20).trans (by decide +kernel)
private theorem C47 : cash [(24,8,20),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F35
private theorem T7_3069 : sieve roster 1 [(24,8,20),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
private theorem F36 : fee56 {0,1,2,4,8,16,24,32} 24 8 21 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 21).trans (by decide +kernel)
private theorem C48 : cash [(24,8,21),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F36
private theorem T7_3070 : sieve roster 1 [(24,8,21),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
private theorem F37 : fee56 {0,1,2,4,8,16,24,32} 24 8 22 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 22).trans (by decide +kernel)
private theorem C49 : cash [(24,8,22),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F37
private theorem T7_3071 : sieve roster 1 [(24,8,22),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
private theorem F38 : fee56 {0,1,2,4,8,16,24,32} 24 8 23 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 23).trans (by decide +kernel)
private theorem C50 : cash [(24,8,23),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F38
private theorem T7_3072 : sieve roster 1 [(24,8,23),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
private theorem F39 : fee56 {0,1,2,4,8,16,24,32} 24 8 25 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 25).trans (by decide +kernel)
private theorem C51 : cash [(24,8,25),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F39
private theorem T7_3073 : sieve roster 1 [(24,8,25),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
private theorem F40 : fee56 {0,1,2,4,8,16,24,32} 24 8 26 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 26).trans (by decide +kernel)
private theorem C52 : cash [(24,8,26),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F40
private theorem T7_3074 : sieve roster 1 [(24,8,26),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
private theorem F41 : fee56 {0,1,2,4,8,16,24,32} 24 8 27 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 27).trans (by decide +kernel)
private theorem C53 : cash [(24,8,27),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C34 F41
private theorem T7_3075 : sieve roster 1 [(24,8,27),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
private theorem F42 : fee56 {0,1,2,4,8,16,32} 16 16 9 ≤ 3 := (cost_packed {0,1,2,4,8,16,32} 16 16 9 0 (by decide +kernel)).trans (by decide +kernel)
private theorem C54 : cash [(16,16,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F42
private theorem F43 : fee56 {0,1,2,4,8,9,16,32} 32 16 48 ≤ 11 := (cost_basic {0,1,2,4,8,9,16,32} 32 16 48).trans (by decide +kernel)
private theorem C55 : cash [(32,16,48),(16,16,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C54 F43
private theorem T7_3088 : sieve roster 1 [(32,16,48),(16,16,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
private theorem F44 : fee56 {0,1,2,4,8,16,32} 16 16 10 ≤ 4 := (cost_forced {0,1,2,4,8,16,32} 16 16 10).trans (by decide +kernel)
private theorem C56 : cash [(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F44
private theorem F45 : fee56 {0,1,2,4,8,10,16,32} 16 16 17 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 16 16 17).trans (by decide +kernel)
private theorem C57 : cash [(16,16,17),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C56 F45
private theorem T7_3090 : sieve roster 1 [(16,16,17),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
private theorem F46 : fee56 {0,1,2,4,8,10,16,32} 16 16 18 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 16 16 18).trans (by decide +kernel)
private theorem C58 : cash [(16,16,18),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C56 F46
private theorem T7_3091 : sieve roster 1 [(16,16,18),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
private theorem F47 : fee56 {0,1,2,4,8,10,16,32} 16 16 19 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 16 16 19).trans (by decide +kernel)
private theorem C59 : cash [(16,16,19),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C56 F47
private theorem T7_3092 : sieve roster 1 [(16,16,19),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
private theorem F48 : fee56 {0,1,2,4,8,10,16,32} 16 16 20 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 16 16 20).trans (by decide +kernel)
private theorem C60 : cash [(16,16,20),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C56 F48
private theorem T7_3093 : sieve roster 1 [(16,16,20),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
private theorem C61 : cash [(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
private theorem C62 : cash [(16,16,24),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C61 F16
private theorem T7_3094 : sieve roster 1 [(16,16,24),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C62 _) _) (by decide +kernel))
private theorem F49 : fee56 {0,1,2,4,8,10,16,32} 16 16 26 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 16 16 26).trans (by decide +kernel)
private theorem C63 : cash [(16,16,26),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C56 F49
private theorem T7_3095 : sieve roster 1 [(16,16,26),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C63 _) _) (by decide +kernel))
private theorem F50 : fee56 {0,1,2,4,8,10,16,32} 32 10 42 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 32 10 42).trans (by decide +kernel)
private theorem C64 : cash [(32,10,42),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C56 F50
private theorem T7_3096 : sieve roster 1 [(32,10,42),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C64 _) _) (by decide +kernel))
private theorem F51 : fee56 {0,1,2,4,8,16,32} 16 16 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,32} 16 16 12).trans (by decide +kernel)
private theorem C65 : cash [(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F51
private theorem F52 : fee56 {0,1,2,4,8,12,16,32} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 12 12 24).trans (by decide +kernel)
private theorem C66 : cash [(12,12,24),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F52
private theorem T7_3113 : sieve roster 1 [(12,12,24),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C66 _) _) (by decide +kernel))
private theorem F53 : fee56 {0,1,2,4,8,12,16,32} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 16 8 24).trans (by decide +kernel)
private theorem C67 : cash [(16,8,24),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F53
private theorem T7_3114 : sieve roster 1 [(16,8,24),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C67 _) _) (by decide +kernel))
private theorem F54 : fee56 {0,1,2,4,8,12,16,32} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,32} 16 12 28).trans (by decide +kernel)
private theorem C68 : cash [(16,12,28),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F54
private theorem T7_3115 : sieve roster 1 [(16,12,28),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C68 _) _) (by decide +kernel))
private theorem C69 : cash [(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
private theorem F55 : fee56 {0,1,2,4,8,12,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 14).trans (by decide +kernel)
private theorem C70 : cash [(16,16,14),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C69 F55
private theorem T7_3116 : sieve roster 1 [(16,16,14),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C70 _) _) (by decide +kernel))
private theorem F56 : fee56 {0,1,2,4,8,12,16,32} 16 16 15 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 15).trans (by decide +kernel)
private theorem C71 : cash [(16,16,15),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F56
private theorem T7_3117 : sieve roster 1 [(16,16,15),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C71 _) _) (by decide +kernel))
private theorem F57 : fee56 {0,1,2,4,8,12,16,32} 16 16 17 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 17).trans (by decide +kernel)
private theorem C72 : cash [(16,16,17),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F57
private theorem T7_3118 : sieve roster 1 [(16,16,17),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C72 _) _) (by decide +kernel))
private theorem C73 : cash [(16,16,18),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C69 F5
private theorem T7_3119 : sieve roster 1 [(16,16,18),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C73 _) _) (by decide +kernel))
private theorem C74 : cash [(16,16,19),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C69 F6
private theorem T7_3120 : sieve roster 1 [(16,16,19),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C74 _) _) (by decide +kernel))
private theorem F58 : fee56 {0,1,2,4,8,12,16,32} 16 16 20 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 20).trans (by decide +kernel)
private theorem C75 : cash [(16,16,20),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F58
private theorem T7_3121 : sieve roster 1 [(16,16,20),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C75 _) _) (by decide +kernel))
private theorem F59 : fee56 {0,1,2,4,8,12,16,32} 16 16 21 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 21).trans (by decide +kernel)
private theorem C76 : cash [(16,16,21),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F59
private theorem T7_3122 : sieve roster 1 [(16,16,21),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C76 _) _) (by decide +kernel))
private theorem F60 : fee56 {0,1,2,4,8,12,16,32} 16 16 22 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 22).trans (by decide +kernel)
private theorem C77 : cash [(16,16,22),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F60
private theorem T7_3123 : sieve roster 1 [(16,16,22),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C77 _) _) (by decide +kernel))
private theorem F61 : fee56 {0,1,2,4,8,12,16,32} 16 16 23 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 23).trans (by decide +kernel)
private theorem C78 : cash [(16,16,23),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F61
private theorem T7_3124 : sieve roster 1 [(16,16,23),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C78 _) _) (by decide +kernel))
private theorem F62 : fee56 {0,1,2,4,8,12,16,32} 16 16 24 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 24).trans (by decide +kernel)
private theorem C79 : cash [(16,16,24),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F62
private theorem T7_3125 : sieve roster 1 [(16,16,24),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C79 _) _) (by decide +kernel))
private theorem F63 : fee56 {0,1,2,4,8,12,16,32} 16 16 28 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 16 16 28).trans (by decide +kernel)
private theorem C80 : cash [(16,16,28),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F63
private theorem T7_3126 : sieve roster 1 [(16,16,28),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C80 _) _) (by decide +kernel))
private theorem F64 : fee56 {0,1,2,4,8,12,16,32} 32 4 36 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 32 4 36).trans (by decide +kernel)
private theorem C81 : cash [(32,4,36),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F64
private theorem T7_3127 : sieve roster 1 [(32,4,36),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C81 _) _) (by decide +kernel))
private theorem F65 : fee56 {0,1,2,4,8,12,16,32} 32 8 40 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,32} 32 8 40).trans (by decide +kernel)
private theorem C82 : cash [(32,8,40),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F65
private theorem T7_3128 : sieve roster 1 [(32,8,40),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C82 _) _) (by decide +kernel))
private theorem F66 : fee56 {0,1,2,4,8,12,16,32} 32 12 44 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 32 12 44).trans (by decide +kernel)
private theorem C83 : cash [(32,12,44),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C65 F66
private theorem T7_3129 : sieve roster 1 [(32,12,44),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C83 _) _) (by decide +kernel))
private theorem F67 : fee56 {0,1,2,4,8,16,32} 16 16 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,32} 16 16 17).trans (by decide +kernel)
private theorem C84 : cash [(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F67
private theorem F68 : fee56 {0,1,2,4,8,16,17,32} 16 8 24 ≤ 7 := (cost_basic {0,1,2,4,8,16,17,32} 16 8 24).trans (by decide +kernel)
private theorem C85 : cash [(16,8,24),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F68
private theorem T7_3213 : sieve roster 1 [(16,8,24),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C85 _) _) (by decide +kernel))
private theorem C86 : cash [(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
private theorem F69 : fee56 {0,1,2,4,8,16,17,32} 16 16 12 ≤ 5 := (cost_forced {0,1,2,4,8,16,17,32} 16 16 12).trans (by decide +kernel)
private theorem C87 : cash [(16,16,12),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C86 F69
private theorem T7_3214 : sieve roster 1 [(16,16,12),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C87 _) _) (by decide +kernel))
private theorem F70 : fee56 {0,1,2,4,8,16,17,32} 16 16 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,17,32} 16 16 13).trans (by decide +kernel)
private theorem C88 : cash [(16,16,13),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C86 F70
private theorem T7_3215 : sieve roster 1 [(16,16,13),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C88 _) _) (by decide +kernel))
private theorem F71 : fee56 {0,1,2,4,8,16,17,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,17,32} 16 16 14).trans (by decide +kernel)
private theorem C89 : cash [(16,16,14),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C86 F71
private theorem T7_3216 : sieve roster 1 [(16,16,14),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C89 _) _) (by decide +kernel))
private theorem F72 : fee56 {0,1,2,4,8,16,17,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,17,32} 16 16 15).trans (by decide +kernel)
private theorem C90 : cash [(16,16,15),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C86 F72
private theorem T7_3217 : sieve roster 1 [(16,16,15),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C90 _) _) (by decide +kernel))
private theorem F73 : fee56 {0,1,2,4,8,16,17,32} 16 16 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,17,32} 16 16 18).trans (by decide +kernel)
private theorem C91 : cash [(16,16,18),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C86 F73
private theorem T7_3218 : sieve roster 1 [(16,16,18),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C91 _) _) (by decide +kernel))
private theorem F74 : fee56 {0,1,2,4,8,16,17,32} 16 16 19 ≤ 6 := (cost_forced {0,1,2,4,8,16,17,32} 16 16 19).trans (by decide +kernel)
private theorem C92 : cash [(16,16,19),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C86 F74
private theorem T7_3219 : sieve roster 1 [(16,16,19),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C92 _) _) (by decide +kernel))
private theorem F75 : fee56 {0,1,2,4,8,16,17,32} 16 16 20 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 20).trans (by decide +kernel)
private theorem C93 : cash [(16,16,20),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F75
private theorem T7_3220 : sieve roster 1 [(16,16,20),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C93 _) _) (by decide +kernel))
private theorem F76 : fee56 {0,1,2,4,8,16,17,32} 16 16 21 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 21).trans (by decide +kernel)
private theorem C94 : cash [(16,16,21),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F76
private theorem T7_3221 : sieve roster 1 [(16,16,21),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C94 _) _) (by decide +kernel))
private theorem F77 : fee56 {0,1,2,4,8,16,17,32} 16 16 22 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 22).trans (by decide +kernel)
private theorem C95 : cash [(16,16,22),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F77
private theorem T7_3222 : sieve roster 1 [(16,16,22),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C95 _) _) (by decide +kernel))
private theorem F78 : fee56 {0,1,2,4,8,16,17,32} 16 16 23 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 23).trans (by decide +kernel)
private theorem C96 : cash [(16,16,23),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F78
private theorem T7_3223 : sieve roster 1 [(16,16,23),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C96 _) _) (by decide +kernel))
private theorem F79 : fee56 {0,1,2,4,8,16,17,32} 16 16 24 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 24).trans (by decide +kernel)
private theorem C97 : cash [(16,16,24),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F79
private theorem T7_3224 : sieve roster 1 [(16,16,24),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C97 _) _) (by decide +kernel))
private theorem F80 : fee56 {0,1,2,4,8,16,17,32} 16 16 25 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 25).trans (by decide +kernel)
private theorem C98 : cash [(16,16,25),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F80
private theorem T7_3225 : sieve roster 1 [(16,16,25),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C98 _) _) (by decide +kernel))
private theorem F81 : fee56 {0,1,2,4,8,16,17,32} 16 16 26 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 26).trans (by decide +kernel)
private theorem C99 : cash [(16,16,26),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F81
private theorem T7_3226 : sieve roster 1 [(16,16,26),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C99 _) _) (by decide +kernel))
private theorem F82 : fee56 {0,1,2,4,8,16,17,32} 16 16 27 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 27).trans (by decide +kernel)
private theorem C100 : cash [(16,16,27),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F82
private theorem T7_3227 : sieve roster 1 [(16,16,27),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C100 _) _) (by decide +kernel))
private theorem F83 : fee56 {0,1,2,4,8,16,17,32} 16 16 28 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 28).trans (by decide +kernel)
private theorem C101 : cash [(16,16,28),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F83
private theorem T7_3228 : sieve roster 1 [(16,16,28),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C101 _) _) (by decide +kernel))
private theorem F84 : fee56 {0,1,2,4,8,16,17,32} 16 16 29 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 29).trans (by decide +kernel)
private theorem C102 : cash [(16,16,29),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F84
private theorem T7_3229 : sieve roster 1 [(16,16,29),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C102 _) _) (by decide +kernel))
private theorem F85 : fee56 {0,1,2,4,8,16,17,32} 16 16 30 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 30).trans (by decide +kernel)
private theorem C103 : cash [(16,16,30),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F85
private theorem T7_3230 : sieve roster 1 [(16,16,30),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C103 _) _) (by decide +kernel))
private theorem F86 : fee56 {0,1,2,4,8,16,17,32} 16 16 31 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 16 16 31).trans (by decide +kernel)
private theorem C104 : cash [(16,16,31),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F86
private theorem T7_3231 : sieve roster 1 [(16,16,31),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C104 _) _) (by decide +kernel))
private theorem F87 : fee56 {0,1,2,4,8,16,17,32} 17 4 21 ≤ 7 := (cost_basic {0,1,2,4,8,16,17,32} 17 4 21).trans (by decide +kernel)
private theorem C105 : cash [(17,4,21),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F87
private theorem T7_3232 : sieve roster 1 [(17,4,21),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C105 _) _) (by decide +kernel))
private theorem F88 : fee56 {0,1,2,4,8,16,17,32} 17 8 25 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 17 8 25).trans (by decide +kernel)
private theorem C106 : cash [(17,8,25),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F88
private theorem T7_3233 : sieve roster 1 [(17,8,25),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C106 _) _) (by decide +kernel))
private theorem F89 : fee56 {0,1,2,4,8,16,17,32} 17 16 33 ≤ 9 := (cost_basic {0,1,2,4,8,16,17,32} 17 16 33).trans (by decide +kernel)
private theorem C107 : cash [(17,16,33),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F89
private theorem T7_3234 : sieve roster 1 [(17,16,33),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C107 _) _) (by decide +kernel))
private theorem F90 : fee56 {0,1,2,4,8,16,17,32} 32 2 34 ≤ 7 := (cost_basic {0,1,2,4,8,16,17,32} 32 2 34).trans (by decide +kernel)
private theorem C108 : cash [(32,2,34),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F90
private theorem T7_3236 : sieve roster 1 [(32,2,34),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C108 _) _) (by decide +kernel))
private theorem F91 : fee56 {0,1,2,4,8,16,17,32} 32 4 36 ≤ 8 := (cost_basic {0,1,2,4,8,16,17,32} 32 4 36).trans (by decide +kernel)
private theorem C109 : cash [(32,4,36),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F91
private theorem T7_3237 : sieve roster 1 [(32,4,36),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C109 _) _) (by decide +kernel))
private theorem F92 : fee56 {0,1,2,4,8,16,17,32} 32 8 40 ≤ 9 := (cost_basic {0,1,2,4,8,16,17,32} 32 8 40).trans (by decide +kernel)
private theorem C110 : cash [(32,8,40),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C84 F92
private theorem T7_3238 : sieve roster 1 [(32,8,40),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C110 _) _) (by decide +kernel))
private theorem F93 : fee56 {0,1,2,4,8,16,32} 16 16 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,32} 16 16 18).trans (by decide +kernel)
private theorem C111 : cash [(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F93
private theorem F94 : fee56 {0,1,2,4,8,16,18,32} 16 8 24 ≤ 7 := (cost_basic {0,1,2,4,8,16,18,32} 16 8 24).trans (by decide +kernel)
private theorem C112 : cash [(16,8,24),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F94
private theorem T7_3242 : sieve roster 1 [(16,8,24),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C112 _) _) (by decide +kernel))
private theorem C113 : cash [(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
private theorem F95 : fee56 {0,1,2,4,8,16,18,32} 16 16 12 ≤ 5 := (cost_forced {0,1,2,4,8,16,18,32} 16 16 12).trans (by decide +kernel)
private theorem C114 : cash [(16,16,12),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C113 F95
private theorem T7_3243 : sieve roster 1 [(16,16,12),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C114 _) _) (by decide +kernel))
private theorem F96 : fee56 {0,1,2,4,8,16,18,32} 16 16 13 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 13).trans (by decide +kernel)
private theorem C115 : cash [(16,16,13),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F96
private theorem T7_3244 : sieve roster 1 [(16,16,13),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C115 _) _) (by decide +kernel))
private theorem F97 : fee56 {0,1,2,4,8,16,18,32} 16 16 14 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 14).trans (by decide +kernel)
private theorem C116 : cash [(16,16,14),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F97
private theorem T7_3245 : sieve roster 1 [(16,16,14),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C116 _) _) (by decide +kernel))
private theorem F98 : fee56 {0,1,2,4,8,16,18,32} 16 16 15 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 15).trans (by decide +kernel)
private theorem C117 : cash [(16,16,15),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F98
private theorem T7_3246 : sieve roster 1 [(16,16,15),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C117 _) _) (by decide +kernel))
private theorem F99 : fee56 {0,1,2,4,8,16,18,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,16,18,32} 16 16 17).trans (by decide +kernel)
private theorem C118 : cash [(16,16,17),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C113 F99
private theorem T7_3247 : sieve roster 1 [(16,16,17),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C118 _) _) (by decide +kernel))
private theorem F100 : fee56 {0,1,2,4,8,16,18,32} 16 16 19 ≤ 6 := (cost_forced {0,1,2,4,8,16,18,32} 16 16 19).trans (by decide +kernel)
private theorem C119 : cash [(16,16,19),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C113 F100
private theorem T7_3248 : sieve roster 1 [(16,16,19),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C119 _) _) (by decide +kernel))
private theorem F101 : fee56 {0,1,2,4,8,16,18,32} 16 16 20 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 20).trans (by decide +kernel)
private theorem C120 : cash [(16,16,20),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F101
private theorem T7_3249 : sieve roster 1 [(16,16,20),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C120 _) _) (by decide +kernel))
private theorem F102 : fee56 {0,1,2,4,8,16,18,32} 16 16 21 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 21).trans (by decide +kernel)
private theorem C121 : cash [(16,16,21),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F102
private theorem T7_3250 : sieve roster 1 [(16,16,21),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C121 _) _) (by decide +kernel))
private theorem F103 : fee56 {0,1,2,4,8,16,18,32} 16 16 22 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 22).trans (by decide +kernel)
private theorem C122 : cash [(16,16,22),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F103
private theorem T7_3251 : sieve roster 1 [(16,16,22),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C122 _) _) (by decide +kernel))
private theorem F104 : fee56 {0,1,2,4,8,16,18,32} 16 16 23 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 23).trans (by decide +kernel)
private theorem C123 : cash [(16,16,23),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F104
private theorem T7_3252 : sieve roster 1 [(16,16,23),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C123 _) _) (by decide +kernel))
private theorem F105 : fee56 {0,1,2,4,8,16,18,32} 16 16 24 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 24).trans (by decide +kernel)
private theorem C124 : cash [(16,16,24),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F105
private theorem T7_3253 : sieve roster 1 [(16,16,24),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C124 _) _) (by decide +kernel))
private theorem F106 : fee56 {0,1,2,4,8,16,18,32} 16 16 25 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 25).trans (by decide +kernel)
private theorem C125 : cash [(16,16,25),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F106
private theorem T7_3254 : sieve roster 1 [(16,16,25),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C125 _) _) (by decide +kernel))
private theorem F107 : fee56 {0,1,2,4,8,16,18,32} 16 16 26 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 26).trans (by decide +kernel)
private theorem C126 : cash [(16,16,26),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F107
private theorem T7_3255 : sieve roster 1 [(16,16,26),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C126 _) _) (by decide +kernel))
private theorem F108 : fee56 {0,1,2,4,8,16,18,32} 16 16 27 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 27).trans (by decide +kernel)
private theorem C127 : cash [(16,16,27),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F108
private theorem T7_3256 : sieve roster 1 [(16,16,27),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C127 _) _) (by decide +kernel))
private theorem F109 : fee56 {0,1,2,4,8,16,18,32} 16 16 28 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 28).trans (by decide +kernel)
private theorem C128 : cash [(16,16,28),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F109
private theorem T7_3257 : sieve roster 1 [(16,16,28),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C128 _) _) (by decide +kernel))
private theorem F110 : fee56 {0,1,2,4,8,16,18,32} 16 16 29 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 29).trans (by decide +kernel)
private theorem C129 : cash [(16,16,29),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F110
private theorem T7_3258 : sieve roster 1 [(16,16,29),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C129 _) _) (by decide +kernel))
private theorem F111 : fee56 {0,1,2,4,8,16,18,32} 16 16 30 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 30).trans (by decide +kernel)
private theorem C130 : cash [(16,16,30),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F111
private theorem T7_3259 : sieve roster 1 [(16,16,30),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C130 _) _) (by decide +kernel))
private theorem F112 : fee56 {0,1,2,4,8,16,18,32} 16 16 31 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 16 16 31).trans (by decide +kernel)
private theorem C131 : cash [(16,16,31),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F112
private theorem T7_3260 : sieve roster 1 [(16,16,31),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C131 _) _) (by decide +kernel))
private theorem F113 : fee56 {0,1,2,4,8,16,18,32} 18 4 22 ≤ 7 := (cost_basic {0,1,2,4,8,16,18,32} 18 4 22).trans (by decide +kernel)
private theorem C132 : cash [(18,4,22),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F113
private theorem T7_3261 : sieve roster 1 [(18,4,22),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C132 _) _) (by decide +kernel))
private theorem F114 : fee56 {0,1,2,4,8,16,18,32} 18 8 26 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 18 8 26).trans (by decide +kernel)
private theorem C133 : cash [(18,8,26),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F114
private theorem T7_3262 : sieve roster 1 [(18,8,26),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C133 _) _) (by decide +kernel))
private theorem F115 : fee56 {0,1,2,4,8,16,18,32} 32 2 34 ≤ 7 := (cost_basic {0,1,2,4,8,16,18,32} 32 2 34).trans (by decide +kernel)
private theorem C134 : cash [(32,2,34),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F115
private theorem T7_3265 : sieve roster 1 [(32,2,34),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C134 _) _) (by decide +kernel))
private theorem F116 : fee56 {0,1,2,4,8,16,18,32} 32 4 36 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,32} 32 4 36).trans (by decide +kernel)
private theorem C135 : cash [(32,4,36),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C111 F116
private theorem T7_3266 : sieve roster 1 [(32,4,36),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C135 _) _) (by decide +kernel))
private theorem F117 : fee56 {0,1,2,4,8,16,32} 16 16 20 ≤ 7 := (cost_forced {0,1,2,4,8,16,32} 16 16 20).trans (by decide +kernel)
private theorem C136 : cash [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F117
private theorem F118 : fee56 {0,1,2,4,8,16,20,32} 16 8 24 ≤ 7 := (cost_basic {0,1,2,4,8,16,20,32} 16 8 24).trans (by decide +kernel)
private theorem C137 : cash [(16,8,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F118
private theorem T7_3271 : sieve roster 1 [(16,8,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C137 _) _) (by decide +kernel))
private theorem F119 : fee56 {0,1,2,4,8,16,20,32} 16 16 12 ≤ 7 := (cost_basic {0,1,2,4,8,16,20,32} 16 16 12).trans (by decide +kernel)
private theorem C138 : cash [(16,16,12),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F119
private theorem T7_3272 : sieve roster 1 [(16,16,12),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C138 _) _) (by decide +kernel))
private theorem C139 : cash [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
private theorem F120 : fee56 {0,1,2,4,8,16,20,32} 16 16 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 13).trans (by decide +kernel)
private theorem C140 : cash [(16,16,13),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C139 F120
private theorem T7_3273 : sieve roster 1 [(16,16,13),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C140 _) _) (by decide +kernel))
private theorem F121 : fee56 {0,1,2,4,8,16,20,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 14).trans (by decide +kernel)
private theorem C141 : cash [(16,16,14),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C139 F121
private theorem T7_3274 : sieve roster 1 [(16,16,14),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C141 _) _) (by decide +kernel))
private theorem F122 : fee56 {0,1,2,4,8,16,20,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 15).trans (by decide +kernel)
private theorem C142 : cash [(16,16,15),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C139 F122
private theorem T7_3275 : sieve roster 1 [(16,16,15),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C142 _) _) (by decide +kernel))
private theorem F123 : fee56 {0,1,2,4,8,16,20,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 17).trans (by decide +kernel)
private theorem C143 : cash [(16,16,17),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C139 F123
private theorem T7_3276 : sieve roster 1 [(16,16,17),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C143 _) _) (by decide +kernel))
private theorem F124 : fee56 {0,1,2,4,8,16,20,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 18).trans (by decide +kernel)
private theorem C144 : cash [(16,16,18),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F124
private theorem T7_3277 : sieve roster 1 [(16,16,18),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C144 _) _) (by decide +kernel))
private theorem F125 : fee56 {0,1,2,4,8,16,20,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 19).trans (by decide +kernel)
private theorem C145 : cash [(16,16,19),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F125
private theorem T7_3278 : sieve roster 1 [(16,16,19),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C145 _) _) (by decide +kernel))
private theorem F126 : fee56 {0,1,2,4,8,16,20,32} 16 16 21 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 21).trans (by decide +kernel)
private theorem C146 : cash [(16,16,21),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F126
private theorem T7_3279 : sieve roster 1 [(16,16,21),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C146 _) _) (by decide +kernel))
private theorem F127 : fee56 {0,1,2,4,8,16,20,32} 16 16 22 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 22).trans (by decide +kernel)
private theorem C147 : cash [(16,16,22),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F127
private theorem T7_3280 : sieve roster 1 [(16,16,22),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C147 _) _) (by decide +kernel))
private theorem F128 : fee56 {0,1,2,4,8,16,20,32} 16 16 23 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,32} 16 16 23).trans (by decide +kernel)
private theorem C148 : cash [(16,16,23),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F128
private theorem T7_3281 : sieve roster 1 [(16,16,23),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C148 _) _) (by decide +kernel))
private theorem B10 : gpK [(16,16,25),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 25 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3283 : sieve roster 1 [(16,16,25),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B10
private theorem B11 : gpK [(16,16,26),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 26 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3284 : sieve roster 1 [(16,16,26),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B11
private theorem B12 : gpK [(16,16,27),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 27 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3285 : sieve roster 1 [(16,16,27),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B12
private theorem B13 : gpK [(16,16,28),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 28 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3286 : sieve roster 1 [(16,16,28),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B13
private theorem B14 : gpK [(16,16,29),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 29 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3287 : sieve roster 1 [(16,16,29),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B14
private theorem B15 : gpK [(16,16,30),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 30 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3288 : sieve roster 1 [(16,16,30),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B15
private theorem B16 : gpK [(16,16,31),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 31 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3289 : sieve roster 1 [(16,16,31),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B16
private theorem F129 : fee56 {0,1,2,4,8,16,20,32} 20 4 24 ≤ 7 := (cost_basic {0,1,2,4,8,16,20,32} 20 4 24).trans (by decide +kernel)
private theorem C149 : cash [(20,4,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F129
private theorem T7_3290 : sieve roster 1 [(20,4,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C149 _) _) (by decide +kernel))
private theorem F130 : fee56 {0,1,2,4,8,16,20,32} 32 2 34 ≤ 7 := (cost_basic {0,1,2,4,8,16,20,32} 32 2 34).trans (by decide +kernel)
private theorem C150 : cash [(32,2,34),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F130
private theorem T7_3294 : sieve roster 1 [(32,2,34),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C150 _) _) (by decide +kernel))
private theorem C151 : cash [(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
private theorem F131 : fee56 {0,1,2,4,8,16,24,32} 16 8 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,32} 16 8 12).trans (by decide +kernel)
private theorem C152 : cash [(16,8,12),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F131
private theorem T7_3300 : sieve roster 1 [(16,8,12),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C152 _) _) (by decide +kernel))
private theorem F132 : fee56 {0,1,2,4,8,16,24,32} 16 8 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,32} 16 8 13).trans (by decide +kernel)
private theorem C153 : cash [(16,8,13),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F132
private theorem T7_3301 : sieve roster 1 [(16,8,13),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C153 _) _) (by decide +kernel))
private theorem F133 : fee56 {0,1,2,4,8,16,24,32} 16 8 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,32} 16 8 14).trans (by decide +kernel)
private theorem C154 : cash [(16,8,14),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F133
private theorem T7_3302 : sieve roster 1 [(16,8,14),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C154 _) _) (by decide +kernel))
private theorem F134 : fee56 {0,1,2,4,8,16,24,32} 16 8 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,32} 16 8 15).trans (by decide +kernel)
private theorem C155 : cash [(16,8,15),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F134
private theorem T7_3303 : sieve roster 1 [(16,8,15),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C155 _) _) (by decide +kernel))
private theorem F135 : fee56 {0,1,2,4,8,16,24,32} 16 8 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 8 17).trans (by decide +kernel)
private theorem C156 : cash [(16,8,17),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F135
private theorem T7_3304 : sieve roster 1 [(16,8,17),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C156 _) _) (by decide +kernel))
private theorem F136 : fee56 {0,1,2,4,8,16,24,32} 16 8 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,32} 16 8 18).trans (by decide +kernel)
private theorem C157 : cash [(16,8,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F136
private theorem T7_3305 : sieve roster 1 [(16,8,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C157 _) _) (by decide +kernel))
private theorem F137 : fee56 {0,1,2,4,8,16,24,32} 16 8 19 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,32} 16 8 19).trans (by decide +kernel)
private theorem C158 : cash [(16,8,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F137
private theorem T7_3306 : sieve roster 1 [(16,8,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C158 _) _) (by decide +kernel))
private theorem F138 : fee56 {0,1,2,4,8,16,24,32} 16 16 12 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 12).trans (by decide +kernel)
private theorem C159 : cash [(16,16,12),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F138
private theorem T7_3311 : sieve roster 1 [(16,16,12),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C159 _) _) (by decide +kernel))
private theorem C160 : cash [(16,16,13),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F23
private theorem T7_3312 : sieve roster 1 [(16,16,13),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C160 _) _) (by decide +kernel))
private theorem C161 : cash [(16,16,14),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F24
private theorem T7_3313 : sieve roster 1 [(16,16,14),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C161 _) _) (by decide +kernel))
private theorem C162 : cash [(16,16,15),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F25
private theorem T7_3314 : sieve roster 1 [(16,16,15),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C162 _) _) (by decide +kernel))
private theorem C163 : cash [(16,16,17),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F26
private theorem T7_3315 : sieve roster 1 [(16,16,17),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C163 _) _) (by decide +kernel))
private theorem F139 : fee56 {0,1,2,4,8,16,24,32} 24 8 12 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 12).trans (by decide +kernel)
private theorem C164 : cash [(24,8,12),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F139
private theorem T7_3330 : sieve roster 1 [(24,8,12),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C164 _) _) (by decide +kernel))
private theorem C165 : cash [(24,8,13),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F29
private theorem T7_3331 : sieve roster 1 [(24,8,13),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C165 _) _) (by decide +kernel))
private theorem C166 : cash [(24,8,14),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F30
private theorem T7_3332 : sieve roster 1 [(24,8,14),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C166 _) _) (by decide +kernel))
private theorem C167 : cash [(24,8,15),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F31
private theorem T7_3333 : sieve roster 1 [(24,8,15),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C167 _) _) (by decide +kernel))
private theorem C168 : cash [(24,8,17),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F32
private theorem T7_3334 : sieve roster 1 [(24,8,17),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C168 _) _) (by decide +kernel))
private theorem C169 : cash [(24,8,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F33
private theorem T7_3335 : sieve roster 1 [(24,8,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C169 _) _) (by decide +kernel))
private theorem C170 : cash [(24,8,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F34
private theorem T7_3336 : sieve roster 1 [(24,8,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C170 _) _) (by decide +kernel))
private theorem C171 : cash [(24,8,20),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F35
private theorem T7_3337 : sieve roster 1 [(24,8,20),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C171 _) _) (by decide +kernel))
private theorem C172 : cash [(24,8,21),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F36
private theorem T7_3338 : sieve roster 1 [(24,8,21),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C172 _) _) (by decide +kernel))
private theorem C173 : cash [(24,8,22),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F37
private theorem T7_3339 : sieve roster 1 [(24,8,22),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C173 _) _) (by decide +kernel))
private theorem C174 : cash [(24,8,23),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F38
private theorem T7_3340 : sieve roster 1 [(24,8,23),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C174 _) _) (by decide +kernel))
private theorem C175 : cash [(24,8,25),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F39
private theorem T7_3341 : sieve roster 1 [(24,8,25),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C175 _) _) (by decide +kernel))
private theorem F140 : fee56 {0,1,2,4,8,16,24,32} 32 2 34 ≤ 6 := (cost_cut {0,1,2,4,8,16,24,32} 32 2 34 4 (by decide +kernel)).trans (by decide +kernel)
private theorem C176 : cash [(32,2,34),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F140
private theorem T7_3350 : sieve roster 1 [(32,2,34),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C176 _) _) (by decide +kernel))
private theorem F141 : fee56 {0,1,2,4,8,16,32} 32 1 33 ≤ 4 := (cost_cut {0,1,2,4,8,16,32} 32 1 33 2 (by decide +kernel)).trans (by decide +kernel)
private theorem C177 : cash [(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F141
private theorem F142 : fee56 {0,1,2,4,8,16,32,33} 32 32 64 ≤ 10 := (cost_basic {0,1,2,4,8,16,32,33} 32 32 64).trans (by decide +kernel)
private theorem C178 : cash [(32,32,64),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,33}) (by decide +kernel) C177 F142
private theorem T7_3356 : sieve roster 1 [(32,32,64),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C178 _) _) (by decide +kernel))
private theorem F143 : fee56 {0,1,2,4,8,16,32,33} 33 16 49 ≤ 10 := (cost_basic {0,1,2,4,8,16,32,33} 33 16 49).trans (by decide +kernel)
private theorem C179 : cash [(33,16,49),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,33}) (by decide +kernel) C177 F143
private theorem T7_3357 : sieve roster 1 [(33,16,49),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C179 _) _) (by decide +kernel))
private theorem F144 : fee56 {0,1,2,4,8,16,32} 32 2 34 ≤ 5 := (cost_cut {0,1,2,4,8,16,32} 32 2 34 4 (by decide +kernel)).trans (by decide +kernel)
private theorem C180 : cash [(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,16,32}) (by decide +kernel) C0 F144
private theorem F145 : fee56 {0,1,2,4,8,16,32,34} 32 16 48 ≤ 9 := (cost_basic {0,1,2,4,8,16,32,34} 32 16 48).trans (by decide +kernel)
private theorem C181 : cash [(32,16,48),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,34}) (by decide +kernel) C180 F145
private theorem T7_3360 : sieve roster 1 [(32,16,48),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C181 _) _) (by decide +kernel))
private theorem F146 : fee56 {0,1,2,4,8,16,32,34} 34 8 42 ≤ 9 := (cost_basic {0,1,2,4,8,16,32,34} 34 8 42).trans (by decide +kernel)
private theorem C182 : cash [(34,8,42),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,34}) (by decide +kernel) C180 F146
private theorem T7_3362 : sieve roster 1 [(34,8,42),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C182 _) _) (by decide +kernel))
private theorem C183 : cash [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
private theorem F147 : fee56 {0,1,2,4,8,16,32,36} 16 16 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 13).trans (by decide +kernel)
private theorem C184 : cash [(16,16,13),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F147
private theorem T7_3366 : sieve roster 1 [(16,16,13),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C184 _) _) (by decide +kernel))
private theorem F148 : fee56 {0,1,2,4,8,16,32,36} 16 16 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 14).trans (by decide +kernel)
private theorem C185 : cash [(16,16,14),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F148
private theorem T7_3367 : sieve roster 1 [(16,16,14),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C185 _) _) (by decide +kernel))
private theorem F149 : fee56 {0,1,2,4,8,16,32,36} 16 16 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 15).trans (by decide +kernel)
private theorem C186 : cash [(16,16,15),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F149
private theorem T7_3368 : sieve roster 1 [(16,16,15),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C186 _) _) (by decide +kernel))
private theorem F150 : fee56 {0,1,2,4,8,16,32,36} 16 16 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 17).trans (by decide +kernel)
private theorem C187 : cash [(16,16,17),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F150
private theorem T7_3369 : sieve roster 1 [(16,16,17),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C187 _) _) (by decide +kernel))
private theorem F151 : fee56 {0,1,2,4,8,16,32,36} 16 16 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 18).trans (by decide +kernel)
private theorem C188 : cash [(16,16,18),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F151
private theorem T7_3370 : sieve roster 1 [(16,16,18),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C188 _) _) (by decide +kernel))
private theorem F152 : fee56 {0,1,2,4,8,16,32,36} 16 16 19 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 19).trans (by decide +kernel)
private theorem C189 : cash [(16,16,19),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F152
private theorem T7_3371 : sieve roster 1 [(16,16,19),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C189 _) _) (by decide +kernel))
private theorem F153 : fee56 {0,1,2,4,8,16,32,36} 16 16 20 ≤ 7 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 20).trans (by decide +kernel)
private theorem C190 : cash [(16,16,20),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F153
private theorem T7_3372 : sieve roster 1 [(16,16,20),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C190 _) _) (by decide +kernel))
private theorem F154 : fee56 {0,1,2,4,8,16,32,36} 16 16 21 ≤ 7 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 21).trans (by decide +kernel)
private theorem C191 : cash [(16,16,21),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F154
private theorem T7_3373 : sieve roster 1 [(16,16,21),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C191 _) _) (by decide +kernel))
private theorem F155 : fee56 {0,1,2,4,8,16,32,36} 16 16 22 ≤ 7 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 22).trans (by decide +kernel)
private theorem C192 : cash [(16,16,22),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F155
private theorem T7_3374 : sieve roster 1 [(16,16,22),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C192 _) _) (by decide +kernel))
private theorem F156 : fee56 {0,1,2,4,8,16,32,36} 16 16 23 ≤ 7 := (cost_forced {0,1,2,4,8,16,32,36} 16 16 23).trans (by decide +kernel)
private theorem C193 : cash [(16,16,23),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,36}) (by decide +kernel) C183 F156
private theorem T7_3375 : sieve roster 1 [(16,16,23),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C193 _) _) (by decide +kernel))
private theorem B17 : gpK [(16,16,25),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 25 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3377 : sieve roster 1 [(16,16,25),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B17
private theorem B18 : gpK [(16,16,26),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 26 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3378 : sieve roster 1 [(16,16,26),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B18
private theorem B19 : gpK [(16,16,27),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 27 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3379 : sieve roster 1 [(16,16,27),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B19
private theorem B20 : gpK [(16,16,28),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 28 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3380 : sieve roster 1 [(16,16,28),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B20
private theorem B21 : gpK [(16,16,29),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 29 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3381 : sieve roster 1 [(16,16,29),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B21
private theorem B22 : gpK [(16,16,30),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 30 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3382 : sieve roster 1 [(16,16,30),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B22
private theorem B23 : gpK [(16,16,31),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 31 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3383 : sieve roster 1 [(16,16,31),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B23
private theorem C194 : cash [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
private theorem F157 : fee56 {0,1,2,4,8,16,32,40} 16 16 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 16 16 12).trans (by decide +kernel)
private theorem C195 : cash [(16,16,12),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F157
private theorem T7_3393 : sieve roster 1 [(16,16,12),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C195 _) _) (by decide +kernel))
private theorem F158 : fee56 {0,1,2,4,8,16,32,40} 16 16 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 16 16 13).trans (by decide +kernel)
private theorem C196 : cash [(16,16,13),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F158
private theorem T7_3394 : sieve roster 1 [(16,16,13),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C196 _) _) (by decide +kernel))
private theorem F159 : fee56 {0,1,2,4,8,16,32,40} 16 16 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 16 16 14).trans (by decide +kernel)
private theorem C197 : cash [(16,16,14),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F159
private theorem T7_3395 : sieve roster 1 [(16,16,14),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C197 _) _) (by decide +kernel))
private theorem F160 : fee56 {0,1,2,4,8,16,32,40} 16 16 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 16 16 15).trans (by decide +kernel)
private theorem C198 : cash [(16,16,15),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F160
private theorem T7_3396 : sieve roster 1 [(16,16,15),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C198 _) _) (by decide +kernel))
private theorem F161 : fee56 {0,1,2,4,8,16,32,40} 16 16 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 16 16 17).trans (by decide +kernel)
private theorem C199 : cash [(16,16,17),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F161
private theorem T7_3397 : sieve roster 1 [(16,16,17),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C199 _) _) (by decide +kernel))
private theorem F162 : fee56 {0,1,2,4,8,16,32,40} 16 16 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,40} 16 16 18).trans (by decide +kernel)
private theorem C200 : cash [(16,16,18),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F162
private theorem T7_3398 : sieve roster 1 [(16,16,18),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C200 _) _) (by decide +kernel))
private theorem F163 : fee56 {0,1,2,4,8,16,32,40} 16 16 19 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,40} 16 16 19).trans (by decide +kernel)
private theorem C201 : cash [(16,16,19),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F163
private theorem T7_3399 : sieve roster 1 [(16,16,19),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C201 _) _) (by decide +kernel))
private theorem B24 : gpK [(16,16,21),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 21 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3401 : sieve roster 1 [(16,16,21),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B24
private theorem B25 : gpK [(16,16,22),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 22 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3402 : sieve roster 1 [(16,16,22),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B25
private theorem B26 : gpK [(16,16,23),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 23 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3403 : sieve roster 1 [(16,16,23),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B26
private theorem B27 : gpK [(16,16,25),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 25 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3405 : sieve roster 1 [(16,16,25),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B27
private theorem B28 : gpK [(16,16,26),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 26 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3406 : sieve roster 1 [(16,16,26),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B28
private theorem B29 : gpK [(16,16,27),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 27 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3407 : sieve roster 1 [(16,16,27),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B29
private theorem B30 : gpK [(16,16,28),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 28 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3408 : sieve roster 1 [(16,16,28),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B30
private theorem B31 : gpK [(16,16,29),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 29 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3409 : sieve roster 1 [(16,16,29),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B31
private theorem B32 : gpK [(16,16,30),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 30 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3410 : sieve roster 1 [(16,16,30),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B32
private theorem B33 : gpK [(16,16,31),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 31 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3411 : sieve roster 1 [(16,16,31),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B33
private theorem F164 : fee56 {0,1,2,4,8,16,32,40} 32 8 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 12).trans (by decide +kernel)
private theorem C202 : cash [(32,8,12),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F164
private theorem T7_3413 : sieve roster 1 [(32,8,12),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C202 _) _) (by decide +kernel))
private theorem F165 : fee56 {0,1,2,4,8,16,32,40} 32 8 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 13).trans (by decide +kernel)
private theorem C203 : cash [(32,8,13),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F165
private theorem T7_3414 : sieve roster 1 [(32,8,13),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C203 _) _) (by decide +kernel))
private theorem F166 : fee56 {0,1,2,4,8,16,32,40} 32 8 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 14).trans (by decide +kernel)
private theorem C204 : cash [(32,8,14),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F166
private theorem T7_3415 : sieve roster 1 [(32,8,14),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C204 _) _) (by decide +kernel))
private theorem F167 : fee56 {0,1,2,4,8,16,32,40} 32 8 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 15).trans (by decide +kernel)
private theorem C205 : cash [(32,8,15),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F167
private theorem T7_3416 : sieve roster 1 [(32,8,15),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C205 _) _) (by decide +kernel))
private theorem F168 : fee56 {0,1,2,4,8,16,32,40} 32 8 17 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 17).trans (by decide +kernel)
private theorem C206 : cash [(32,8,17),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F168
private theorem T7_3417 : sieve roster 1 [(32,8,17),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C206 _) _) (by decide +kernel))
private theorem F169 : fee56 {0,1,2,4,8,16,32,40} 32 8 18 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 18).trans (by decide +kernel)
private theorem C207 : cash [(32,8,18),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F169
private theorem T7_3418 : sieve roster 1 [(32,8,18),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C207 _) _) (by decide +kernel))
private theorem F170 : fee56 {0,1,2,4,8,16,32,40} 32 8 19 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 19).trans (by decide +kernel)
private theorem C208 : cash [(32,8,19),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F170
private theorem T7_3419 : sieve roster 1 [(32,8,19),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C208 _) _) (by decide +kernel))
private theorem F171 : fee56 {0,1,2,4,8,16,32,40} 32 8 20 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 20).trans (by decide +kernel)
private theorem C209 : cash [(32,8,20),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F171
private theorem T7_3420 : sieve roster 1 [(32,8,20),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C209 _) _) (by decide +kernel))
private theorem F172 : fee56 {0,1,2,4,8,16,32,40} 32 8 21 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 21).trans (by decide +kernel)
private theorem C210 : cash [(32,8,21),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F172
private theorem T7_3421 : sieve roster 1 [(32,8,21),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C210 _) _) (by decide +kernel))
private theorem F173 : fee56 {0,1,2,4,8,16,32,40} 32 8 22 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 22).trans (by decide +kernel)
private theorem C211 : cash [(32,8,22),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F173
private theorem T7_3422 : sieve roster 1 [(32,8,22),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C211 _) _) (by decide +kernel))
private theorem F174 : fee56 {0,1,2,4,8,16,32,40} 32 8 23 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 23).trans (by decide +kernel)
private theorem C212 : cash [(32,8,23),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F174
private theorem T7_3423 : sieve roster 1 [(32,8,23),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C212 _) _) (by decide +kernel))
private theorem F175 : fee56 {0,1,2,4,8,16,32,40} 32 8 24 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 24).trans (by decide +kernel)
private theorem C213 : cash [(32,8,24),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F175
private theorem T7_3424 : sieve roster 1 [(32,8,24),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C213 _) _) (by decide +kernel))
private theorem F176 : fee56 {0,1,2,4,8,16,32,40} 32 8 25 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 25).trans (by decide +kernel)
private theorem C214 : cash [(32,8,25),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F176
private theorem T7_3425 : sieve roster 1 [(32,8,25),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C214 _) _) (by decide +kernel))
private theorem F177 : fee56 {0,1,2,4,8,16,32,40} 32 8 26 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 26).trans (by decide +kernel)
private theorem C215 : cash [(32,8,26),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F177
private theorem T7_3426 : sieve roster 1 [(32,8,26),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C215 _) _) (by decide +kernel))
private theorem F178 : fee56 {0,1,2,4,8,16,32,40} 32 8 27 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 27).trans (by decide +kernel)
private theorem C216 : cash [(32,8,27),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F178
private theorem T7_3427 : sieve roster 1 [(32,8,27),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C216 _) _) (by decide +kernel))
private theorem F179 : fee56 {0,1,2,4,8,16,32,40} 32 8 28 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 28).trans (by decide +kernel)
private theorem C217 : cash [(32,8,28),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F179
private theorem T7_3428 : sieve roster 1 [(32,8,28),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C217 _) _) (by decide +kernel))
private theorem F180 : fee56 {0,1,2,4,8,16,32,40} 32 8 29 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 29).trans (by decide +kernel)
private theorem C218 : cash [(32,8,29),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F180
private theorem T7_3429 : sieve roster 1 [(32,8,29),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C218 _) _) (by decide +kernel))
private theorem F181 : fee56 {0,1,2,4,8,16,32,40} 32 8 30 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 30).trans (by decide +kernel)
private theorem C219 : cash [(32,8,30),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F181
private theorem T7_3430 : sieve roster 1 [(32,8,30),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C219 _) _) (by decide +kernel))
private theorem F182 : fee56 {0,1,2,4,8,16,32,40} 32 8 31 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 31).trans (by decide +kernel)
private theorem C220 : cash [(32,8,31),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F182
private theorem T7_3431 : sieve roster 1 [(32,8,31),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C220 _) _) (by decide +kernel))
private theorem F183 : fee56 {0,1,2,4,8,16,32,40} 32 8 33 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,40} 32 8 33).trans (by decide +kernel)
private theorem C221 : cash [(32,8,33),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F183
private theorem T7_3432 : sieve roster 1 [(32,8,33),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C221 _) _) (by decide +kernel))
private theorem B34 : gpK [(32,8,35),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 8 35 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3434 : sieve roster 1 [(32,8,35),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B34
private theorem B35 : gpK [(32,8,37),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 8 37 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3436 : sieve roster 1 [(32,8,37),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B35
private theorem B36 : gpK [(32,8,38),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 8 38 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3437 : sieve roster 1 [(32,8,38),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B36
private theorem B37 : gpK [(32,8,39),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 8 39 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3438 : sieve roster 1 [(32,8,39),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B37
private theorem F184 : fee56 {0,1,2,4,8,16,32,40} 40 2 42 ≤ 6 := (cost_cut {0,1,2,4,8,16,32,40} 40 2 42 4 (by decide +kernel)).trans (by decide +kernel)
private theorem C222 : cash [(40,2,42),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,40}) (by decide +kernel) C194 F184
private theorem T7_3441 : sieve roster 1 [(40,2,42),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C222 _) _) (by decide +kernel))
private theorem C223 : cash [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 27 := (tab_basic _).trans (by decide +kernel)
private theorem F185 : fee56 {0,1,2,4,8,16,32,48} 8 8 11 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 8 8 11).trans (by decide +kernel)
private theorem C224 : cash [(8,8,11),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F185
private theorem T7_3447 : sieve roster 1 [(8,8,11),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C224 _) _) (by decide +kernel))
private theorem B38 : gpK [(8,8,13),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 13 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3449 : sieve roster 1 [(8,8,13),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B38
private theorem B39 : gpK [(8,8,14),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 14 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3450 : sieve roster 1 [(8,8,14),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B39
private theorem B40 : gpK [(8,8,15),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 15 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3451 : sieve roster 1 [(8,8,15),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B40
private theorem F186 : fee56 {0,1,2,4,8,16,32,48} 16 16 11 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 16 16 11).trans (by decide +kernel)
private theorem C225 : cash [(16,16,11),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F186
private theorem T7_3454 : sieve roster 1 [(16,16,11),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C225 _) _) (by decide +kernel))
private theorem F187 : fee56 {0,1,2,4,8,16,32,48} 16 16 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 16 16 12).trans (by decide +kernel)
private theorem C226 : cash [(16,16,12),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F187
private theorem T7_3455 : sieve roster 1 [(16,16,12),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C226 _) _) (by decide +kernel))
private theorem F188 : fee56 {0,1,2,4,8,16,32,48} 16 16 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 16 16 13).trans (by decide +kernel)
private theorem C227 : cash [(16,16,13),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F188
private theorem T7_3456 : sieve roster 1 [(16,16,13),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C227 _) _) (by decide +kernel))
private theorem F189 : fee56 {0,1,2,4,8,16,32,48} 16 16 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 16 16 14).trans (by decide +kernel)
private theorem C228 : cash [(16,16,14),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F189
private theorem T7_3457 : sieve roster 1 [(16,16,14),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C228 _) _) (by decide +kernel))
private theorem F190 : fee56 {0,1,2,4,8,16,32,48} 16 16 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 16 16 15).trans (by decide +kernel)
private theorem C229 : cash [(16,16,15),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F190
private theorem T7_3458 : sieve roster 1 [(16,16,15),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C229 _) _) (by decide +kernel))
private theorem F191 : fee56 {0,1,2,4,8,16,32,48} 16 16 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 16 16 17).trans (by decide +kernel)
private theorem C230 : cash [(16,16,17),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F191
private theorem T7_3459 : sieve roster 1 [(16,16,17),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C230 _) _) (by decide +kernel))
private theorem B41 : gpK [(16,16,19),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 19 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3461 : sieve roster 1 [(16,16,19),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B41
private theorem B42 : gpK [(16,16,21),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 21 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3463 : sieve roster 1 [(16,16,21),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B42
private theorem B43 : gpK [(16,16,22),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 22 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3464 : sieve roster 1 [(16,16,22),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B43
private theorem B44 : gpK [(16,16,23),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 23 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3465 : sieve roster 1 [(16,16,23),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B44
private theorem B45 : gpK [(16,16,25),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 25 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3467 : sieve roster 1 [(16,16,25),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B45
private theorem B46 : gpK [(16,16,26),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 26 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3468 : sieve roster 1 [(16,16,26),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B46
private theorem B47 : gpK [(16,16,27),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 27 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3469 : sieve roster 1 [(16,16,27),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B47
private theorem B48 : gpK [(16,16,28),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 28 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3470 : sieve roster 1 [(16,16,28),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B48
private theorem B49 : gpK [(16,16,29),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 29 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3471 : sieve roster 1 [(16,16,29),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B49
private theorem B50 : gpK [(16,16,30),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 30 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3472 : sieve roster 1 [(16,16,30),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B50
private theorem B51 : gpK [(16,16,31),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 31 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3473 : sieve roster 1 [(16,16,31),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B51
private theorem F192 : fee56 {0,1,2,4,8,16,32,48} 32 2 34 ≤ 5 := (cost_cut {0,1,2,4,8,16,32,48} 32 2 34 4 (by decide +kernel)).trans (by decide +kernel)
private theorem C231 : cash [(32,2,34),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F192
private theorem T7_3474 : sieve roster 1 [(32,2,34),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C231 _) _) (by decide +kernel))
private theorem F193 : fee56 {0,1,2,4,8,16,32,48} 32 16 11 ≤ 1 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 11).trans (by decide +kernel)
private theorem C232 : cash [(32,16,11),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F193
private theorem T7_3477 : sieve roster 1 [(32,16,11),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C232 _) _) (by decide +kernel))
private theorem F194 : fee56 {0,1,2,4,8,16,32,48} 32 16 12 ≤ 1 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 12).trans (by decide +kernel)
private theorem C233 : cash [(32,16,12),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F194
private theorem T7_3478 : sieve roster 1 [(32,16,12),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C233 _) _) (by decide +kernel))
private theorem F195 : fee56 {0,1,2,4,8,16,32,48} 32 16 13 ≤ 1 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 13).trans (by decide +kernel)
private theorem C234 : cash [(32,16,13),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F195
private theorem T7_3479 : sieve roster 1 [(32,16,13),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C234 _) _) (by decide +kernel))
private theorem F196 : fee56 {0,1,2,4,8,16,32,48} 32 16 14 ≤ 1 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 14).trans (by decide +kernel)
private theorem C235 : cash [(32,16,14),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F196
private theorem T7_3480 : sieve roster 1 [(32,16,14),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C235 _) _) (by decide +kernel))
private theorem F197 : fee56 {0,1,2,4,8,16,32,48} 32 16 15 ≤ 1 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 15).trans (by decide +kernel)
private theorem C236 : cash [(32,16,15),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F197
private theorem T7_3481 : sieve roster 1 [(32,16,15),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C236 _) _) (by decide +kernel))
private theorem F198 : fee56 {0,1,2,4,8,16,32,48} 32 16 17 ≤ 2 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 17).trans (by decide +kernel)
private theorem C237 : cash [(32,16,17),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F198
private theorem T7_3482 : sieve roster 1 [(32,16,17),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C237 _) _) (by decide +kernel))
private theorem F199 : fee56 {0,1,2,4,8,16,32,48} 32 16 18 ≤ 3 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 18).trans (by decide +kernel)
private theorem C238 : cash [(32,16,18),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F199
private theorem T7_3483 : sieve roster 1 [(32,16,18),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C238 _) _) (by decide +kernel))
private theorem F200 : fee56 {0,1,2,4,8,16,32,48} 32 16 19 ≤ 3 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 19).trans (by decide +kernel)
private theorem C239 : cash [(32,16,19),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F200
private theorem T7_3484 : sieve roster 1 [(32,16,19),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C239 _) _) (by decide +kernel))
private theorem F201 : fee56 {0,1,2,4,8,16,32,48} 32 16 20 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 20).trans (by decide +kernel)
private theorem C240 : cash [(32,16,20),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F201
private theorem T7_3485 : sieve roster 1 [(32,16,20),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C240 _) _) (by decide +kernel))
private theorem F202 : fee56 {0,1,2,4,8,16,32,48} 32 16 21 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 21).trans (by decide +kernel)
private theorem C241 : cash [(32,16,21),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F202
private theorem T7_3486 : sieve roster 1 [(32,16,21),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C241 _) _) (by decide +kernel))
private theorem F203 : fee56 {0,1,2,4,8,16,32,48} 32 16 22 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 22).trans (by decide +kernel)
private theorem C242 : cash [(32,16,22),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F203
private theorem T7_3487 : sieve roster 1 [(32,16,22),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C242 _) _) (by decide +kernel))
private theorem F204 : fee56 {0,1,2,4,8,16,32,48} 32 16 23 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 23).trans (by decide +kernel)
private theorem C243 : cash [(32,16,23),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F204
private theorem T7_3488 : sieve roster 1 [(32,16,23),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C243 _) _) (by decide +kernel))
private theorem F205 : fee56 {0,1,2,4,8,16,32,48} 32 16 24 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 24).trans (by decide +kernel)
private theorem C244 : cash [(32,16,24),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F205
private theorem T7_3489 : sieve roster 1 [(32,16,24),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C244 _) _) (by decide +kernel))
private theorem F206 : fee56 {0,1,2,4,8,16,32,48} 32 16 25 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 25).trans (by decide +kernel)
private theorem C245 : cash [(32,16,25),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F206
private theorem T7_3490 : sieve roster 1 [(32,16,25),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C245 _) _) (by decide +kernel))
private theorem F207 : fee56 {0,1,2,4,8,16,32,48} 32 16 26 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 26).trans (by decide +kernel)
private theorem C246 : cash [(32,16,26),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F207
private theorem T7_3491 : sieve roster 1 [(32,16,26),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C246 _) _) (by decide +kernel))
private theorem F208 : fee56 {0,1,2,4,8,16,32,48} 32 16 27 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 27).trans (by decide +kernel)
private theorem C247 : cash [(32,16,27),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F208
private theorem T7_3492 : sieve roster 1 [(32,16,27),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C247 _) _) (by decide +kernel))
private theorem F209 : fee56 {0,1,2,4,8,16,32,48} 32 16 28 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 28).trans (by decide +kernel)
private theorem C248 : cash [(32,16,28),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F209
private theorem T7_3493 : sieve roster 1 [(32,16,28),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C248 _) _) (by decide +kernel))
private theorem F210 : fee56 {0,1,2,4,8,16,32,48} 32 16 29 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 29).trans (by decide +kernel)
private theorem C249 : cash [(32,16,29),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F210
private theorem T7_3494 : sieve roster 1 [(32,16,29),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C249 _) _) (by decide +kernel))
private theorem F211 : fee56 {0,1,2,4,8,16,32,48} 32 16 30 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 30).trans (by decide +kernel)
private theorem C250 : cash [(32,16,30),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F211
private theorem T7_3495 : sieve roster 1 [(32,16,30),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C250 _) _) (by decide +kernel))
private theorem F212 : fee56 {0,1,2,4,8,16,32,48} 32 16 31 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,48} 32 16 31).trans (by decide +kernel)
private theorem C251 : cash [(32,16,31),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F212
private theorem T7_3496 : sieve roster 1 [(32,16,31),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C251 _) _) (by decide +kernel))
private theorem B52 : gpK [(32,16,35),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 35 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3499 : sieve roster 1 [(32,16,35),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B52
private theorem B53 : gpK [(32,16,37),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 37 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3501 : sieve roster 1 [(32,16,37),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B53
private theorem B54 : gpK [(32,16,38),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 38 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3502 : sieve roster 1 [(32,16,38),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B54
private theorem B55 : gpK [(32,16,39),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 39 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3503 : sieve roster 1 [(32,16,39),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B55
private theorem B56 : gpK [(32,16,41),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 41 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3505 : sieve roster 1 [(32,16,41),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B56
private theorem B57 : gpK [(32,16,42),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 42 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3506 : sieve roster 1 [(32,16,42),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B57
private theorem B58 : gpK [(32,16,43),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 43 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3507 : sieve roster 1 [(32,16,43),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B58
private theorem B59 : gpK [(32,16,44),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 44 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3508 : sieve roster 1 [(32,16,44),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B59
private theorem B60 : gpK [(32,16,45),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 45 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3509 : sieve roster 1 [(32,16,45),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B60
private theorem B61 : gpK [(32,16,46),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 46 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3510 : sieve roster 1 [(32,16,46),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B61
private theorem B62 : gpK [(32,16,47),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 16 47 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3511 : sieve roster 1 [(32,16,47),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B62
private theorem F213 : fee56 {0,1,2,4,8,16,32,48} 48 1 49 ≤ 5 := (cost_cut {0,1,2,4,8,16,32,48} 48 1 49 2 (by decide +kernel)).trans (by decide +kernel)
private theorem C252 : cash [(48,1,49),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,48}) (by decide +kernel) C223 F213
private theorem T7_3513 : sieve roster 1 [(48,1,49),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C252 _) _) (by decide +kernel))
private theorem B63 : gpK [(8,8,11),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 11 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3522 : sieve roster 1 [(8,8,11),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B63
private theorem B64 : gpK [(8,8,13),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 13 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3524 : sieve roster 1 [(8,8,13),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B64
private theorem B65 : gpK [(8,8,14),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 14 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3525 : sieve roster 1 [(8,8,14),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B65
private theorem B66 : gpK [(8,8,15),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 15 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3526 : sieve roster 1 [(8,8,15),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B66
private theorem C253 : cash [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := (tab_basic _).trans (by decide +kernel)
private theorem F214 : fee56 {0,1,2,4,8,16,32,64} 16 2 18 ≤ 4 := (cost_cut {0,1,2,4,8,16,32,64} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
private theorem C254 : cash [(16,2,18),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F214
private theorem T7_3527 : sieve roster 1 [(16,2,18),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C254 _) _) (by decide +kernel))
private theorem F215 : fee56 {0,1,2,4,8,16,32,64} 16 16 10 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,64} 16 16 10).trans (by decide +kernel)
private theorem C255 : cash [(16,16,10),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F215
private theorem T7_3530 : sieve roster 1 [(16,16,10),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C255 _) _) (by decide +kernel))
private theorem F216 : fee56 {0,1,2,4,8,16,32,64} 16 16 11 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,64} 16 16 11).trans (by decide +kernel)
private theorem C256 : cash [(16,16,11),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F216
private theorem T7_3531 : sieve roster 1 [(16,16,11),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C256 _) _) (by decide +kernel))
private theorem F217 : fee56 {0,1,2,4,8,16,32,64} 16 16 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,64} 16 16 12).trans (by decide +kernel)
private theorem C257 : cash [(16,16,12),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F217
private theorem T7_3532 : sieve roster 1 [(16,16,12),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C257 _) _) (by decide +kernel))
private theorem F218 : fee56 {0,1,2,4,8,16,32,64} 16 16 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,64} 16 16 13).trans (by decide +kernel)
private theorem C258 : cash [(16,16,13),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F218
private theorem T7_3533 : sieve roster 1 [(16,16,13),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C258 _) _) (by decide +kernel))
private theorem F219 : fee56 {0,1,2,4,8,16,32,64} 16 16 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,64} 16 16 14).trans (by decide +kernel)
private theorem C259 : cash [(16,16,14),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F219
private theorem T7_3534 : sieve roster 1 [(16,16,14),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C259 _) _) (by decide +kernel))
private theorem F220 : fee56 {0,1,2,4,8,16,32,64} 16 16 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,32,64} 16 16 15).trans (by decide +kernel)
private theorem C260 : cash [(16,16,15),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F220
private theorem T7_3535 : sieve roster 1 [(16,16,15),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C260 _) _) (by decide +kernel))
private theorem B67 : gpK [(16,16,19),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 19 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3538 : sieve roster 1 [(16,16,19),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B67
private theorem B68 : gpK [(16,16,21),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 21 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3540 : sieve roster 1 [(16,16,21),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B68
private theorem B69 : gpK [(16,16,22),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 22 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3541 : sieve roster 1 [(16,16,22),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B69
private theorem B70 : gpK [(16,16,23),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 23 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3542 : sieve roster 1 [(16,16,23),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B70
private theorem B71 : gpK [(16,16,25),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 25 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3544 : sieve roster 1 [(16,16,25),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B71
private theorem B72 : gpK [(16,16,26),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 26 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3545 : sieve roster 1 [(16,16,26),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B72
private theorem B73 : gpK [(16,16,27),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 27 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3546 : sieve roster 1 [(16,16,27),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B73
private theorem B74 : gpK [(16,16,28),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 28 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3547 : sieve roster 1 [(16,16,28),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B74
private theorem B75 : gpK [(16,16,29),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 29 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3548 : sieve roster 1 [(16,16,29),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B75
private theorem B76 : gpK [(16,16,30),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 30 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3549 : sieve roster 1 [(16,16,30),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B76
private theorem B77 : gpK [(16,16,31),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 31 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3550 : sieve roster 1 [(16,16,31),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B77
private theorem F221 : fee56 {0,1,2,4,8,16,32,64} 32 1 33 ≤ 4 := (cost_cut {0,1,2,4,8,16,32,64} 32 1 33 2 (by decide +kernel)).trans (by decide +kernel)
private theorem C261 : cash [(32,1,33),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F221
private theorem T7_3551 : sieve roster 1 [(32,1,33),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C261 _) _) (by decide +kernel))
private theorem F222 : fee56 {0,1,2,4,8,16,32,64} 32 32 10 ≤ 4 := (cost_packed {0,1,2,4,8,16,32,64} 32 32 10 0 (by decide +kernel)).trans (by decide +kernel)
private theorem C262 : cash [(32,32,10),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F222
private theorem T7_3556 : sieve roster 1 [(32,32,10),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C262 _) _) (by decide +kernel))
private theorem F223 : fee56 {0,1,2,4,8,16,32,64} 32 32 11 ≤ 4 := (cost_packed {0,1,2,4,8,16,32,64} 32 32 11 0 (by decide +kernel)).trans (by decide +kernel)
private theorem C263 : cash [(32,32,11),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F223
private theorem T7_3557 : sieve roster 1 [(32,32,11),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C263 _) _) (by decide +kernel))
private theorem B78 : gpK [(32,32,13),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 13 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3559 : sieve roster 1 [(32,32,13),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B78
private theorem B79 : gpK [(32,32,14),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 14 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3560 : sieve roster 1 [(32,32,14),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B79
private theorem B80 : gpK [(32,32,15),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 15 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3561 : sieve roster 1 [(32,32,15),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B80
private theorem B81 : gpK [(32,32,19),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 19 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3564 : sieve roster 1 [(32,32,19),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B81
private theorem B82 : gpK [(32,32,21),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 21 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3566 : sieve roster 1 [(32,32,21),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B82
private theorem B83 : gpK [(32,32,22),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 22 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3567 : sieve roster 1 [(32,32,22),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B83
private theorem B84 : gpK [(32,32,23),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 23 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3568 : sieve roster 1 [(32,32,23),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B84
private theorem B85 : gpK [(32,32,25),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 25 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3570 : sieve roster 1 [(32,32,25),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B85
private theorem B86 : gpK [(32,32,26),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 26 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3571 : sieve roster 1 [(32,32,26),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B86
private theorem B87 : gpK [(32,32,27),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 27 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3572 : sieve roster 1 [(32,32,27),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B87
private theorem B88 : gpK [(32,32,28),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 28 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3573 : sieve roster 1 [(32,32,28),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B88
private theorem B89 : gpK [(32,32,29),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 29 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3574 : sieve roster 1 [(32,32,29),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B89
private theorem B90 : gpK [(32,32,30),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 30 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3575 : sieve roster 1 [(32,32,30),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B90
private theorem B91 : gpK [(32,32,31),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 31 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem T7_3576 : sieve roster 1 [(32,32,31),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B91
private theorem C264 : cash [(16,16,24),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C20 F11
private theorem F224 : fee56 {0,1,2,4,8,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,16,24,32} 32 24 56).trans (by decide +kernel)
private theorem C265 : cash [(32,24,56),(16,16,24),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C264 F224
private theorem L8_1023 : sieve roster 0 [(32,24,56),(16,16,24),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C265 (by decide +kernel)
private theorem L8_1027 : sieve roster 0 [(32,24,17),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1028 : sieve roster 0 [(32,24,18),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1029 : sieve roster 0 [(32,24,19),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1030 : sieve roster 0 [(32,24,20),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1031 : sieve roster 0 [(32,24,21),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1032 : sieve roster 0 [(32,24,22),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1033 : sieve roster 0 [(32,24,23),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1034 : sieve roster 0 [(32,24,25),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1035 : sieve roster 0 [(32,24,26),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1036 : sieve roster 0 [(32,24,27),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1037 : sieve roster 0 [(32,24,28),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1038 : sieve roster 0 [(32,24,29),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1039 : sieve roster 0 [(32,24,30),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1040 : sieve roster 0 [(32,24,31),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1041 : sieve roster 0 [(32,24,33),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1042 : sieve roster 0 [(32,24,34),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1043 : sieve roster 0 [(32,24,35),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1044 : sieve roster 0 [(32,24,36),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1045 : sieve roster 0 [(32,24,37),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1046 : sieve roster 0 [(32,24,38),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1047 : sieve roster 0 [(32,24,39),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1048 : sieve roster 0 [(32,24,40),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1049 : sieve roster 0 [(32,24,41),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1050 : sieve roster 0 [(32,24,42),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1051 : sieve roster 0 [(32,24,43),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1052 : sieve roster 0 [(32,24,44),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1053 : sieve roster 0 [(32,24,45),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1054 : sieve roster 0 [(32,24,46),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1055 : sieve roster 0 [(32,24,47),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1056 : sieve roster 0 [(32,24,48),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1057 : sieve roster 0 [(32,24,49),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1058 : sieve roster 0 [(32,24,50),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1059 : sieve roster 0 [(32,24,51),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1060 : sieve roster 0 [(32,24,52),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1061 : sieve roster 0 [(32,24,53),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1062 : sieve roster 0 [(32,24,54),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1063 : sieve roster 0 [(32,24,55),(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1064 : sieve roster 0 [(32,24,56),(32,32,64),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1065 : sieve roster 0 [(32,32,56),(32,32,64),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem F225 : fee56 {0,1,2,4,8,16,20,32} 16 16 24 ≤ 8 := (cost_basic {0,1,2,4,8,16,20,32} 16 16 24).trans (by decide +kernel)
private theorem C266 : cash [(16,16,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F225
private theorem F226 : fee56 {0,1,2,4,8,16,20,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,16,20,24,32} 32 24 56).trans (by decide +kernel)
private theorem C267 : cash [(32,24,56),(16,16,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,20,24,32}) (by decide +kernel) C266 F226
private theorem L8_1085 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C267 (by decide +kernel)
private theorem F227 : fee56 {0,1,2,4,8,16,20,32} 20 16 36 ≤ 9 := (cost_basic {0,1,2,4,8,16,20,32} 20 16 36).trans (by decide +kernel)
private theorem C268 : cash [(20,16,36),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F227
private theorem F228 : fee56 {0,1,2,4,8,16,20,32,36} 36 20 56 ≤ 12 := (cost_basic {0,1,2,4,8,16,20,32,36} 36 20 56).trans (by decide +kernel)
private theorem C269 : cash [(36,20,56),(20,16,36),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,20,32,36}) (by decide +kernel) C268 F228
private theorem L8_1086 : sieve roster 0 [(36,20,56),(20,16,36),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C269 (by decide +kernel)
private theorem F229 : fee56 {0,1,2,4,8,16,20,32} 20 20 40 ≤ 10 := (cost_basic {0,1,2,4,8,16,20,32} 20 20 40).trans (by decide +kernel)
private theorem C270 : cash [(20,20,40),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,20,32}) (by decide +kernel) C136 F229
private theorem F230 : fee56 {0,1,2,4,8,16,20,32,40} 40 16 56 ≤ 11 := (cost_basic {0,1,2,4,8,16,20,32,40} 40 16 56).trans (by decide +kernel)
private theorem C271 : cash [(40,16,56),(20,20,40),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,20,32,40}) (by decide +kernel) C270 F230
private theorem L8_1087 : sieve roster 0 [(40,16,56),(20,20,40),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C271 (by decide +kernel)
private theorem C272 : cash [(16,16,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F27
private theorem F231 : fee56 {0,1,2,4,8,16,18,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,16,18,24,32} 32 24 56).trans (by decide +kernel)
private theorem C273 : cash [(32,24,56),(16,16,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,18,24,32}) (by decide +kernel) C272 F231
private theorem L8_1092 : sieve roster 0 [(32,24,56),(16,16,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C273 (by decide +kernel)
private theorem C274 : cash [(16,16,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C151 F28
private theorem F232 : fee56 {0,1,2,4,8,16,19,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,16,19,24,32} 32 24 56).trans (by decide +kernel)
private theorem C275 : cash [(32,24,56),(16,16,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,19,24,32}) (by decide +kernel) C274 F232
private theorem L8_1093 : sieve roster 0 [(32,24,56),(16,16,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C275 (by decide +kernel)
private theorem L8_1094 : sieve roster 0 [(32,24,56),(16,16,20),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem L8_1095 : sieve roster 0 [(32,24,56),(16,16,21),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem L8_1096 : sieve roster 0 [(32,24,56),(16,16,22),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem L8_1097 : sieve roster 0 [(32,24,56),(16,16,23),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem L8_1108 : sieve roster 0 [(32,24,56),(24,24,48),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem L8_1109 : sieve roster 0 [(32,24,56),(32,16,48),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem L8_1110 : sieve roster 0 [(24,24,48),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1111 : sieve roster 0 [(32,16,48),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1112 : sieve roster 0 [(32,24,15),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1113 : sieve roster 0 [(32,24,17),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1114 : sieve roster 0 [(32,24,18),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1115 : sieve roster 0 [(32,24,19),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1116 : sieve roster 0 [(32,24,20),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1117 : sieve roster 0 [(32,24,21),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1118 : sieve roster 0 [(32,24,22),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1119 : sieve roster 0 [(32,24,23),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1120 : sieve roster 0 [(32,24,25),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1121 : sieve roster 0 [(32,24,26),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1122 : sieve roster 0 [(32,24,27),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1123 : sieve roster 0 [(32,24,28),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1124 : sieve roster 0 [(32,24,29),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1125 : sieve roster 0 [(32,24,30),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1126 : sieve roster 0 [(32,24,31),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1127 : sieve roster 0 [(32,24,33),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1128 : sieve roster 0 [(32,24,34),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1129 : sieve roster 0 [(32,24,35),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1130 : sieve roster 0 [(32,24,36),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1131 : sieve roster 0 [(32,24,37),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1132 : sieve roster 0 [(32,24,38),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1133 : sieve roster 0 [(32,24,39),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1134 : sieve roster 0 [(32,24,40),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1135 : sieve roster 0 [(32,24,41),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1136 : sieve roster 0 [(32,24,42),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1137 : sieve roster 0 [(32,24,43),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1138 : sieve roster 0 [(32,24,44),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1139 : sieve roster 0 [(32,24,45),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1140 : sieve roster 0 [(32,24,46),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1141 : sieve roster 0 [(32,24,47),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1142 : sieve roster 0 [(32,24,48),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1143 : sieve roster 0 [(32,24,49),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1144 : sieve roster 0 [(32,24,50),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1145 : sieve roster 0 [(32,24,51),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1146 : sieve roster 0 [(32,24,52),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1147 : sieve roster 0 [(32,24,53),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1148 : sieve roster 0 [(32,24,54),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1149 : sieve roster 0 [(32,24,55),(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1150 : sieve roster 0 [(32,24,56),(32,32,64),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1151 : sieve roster 0 [(32,32,56),(32,32,64),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem C276 : cash [(33,33,56),(33,33,66),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1152 : sieve roster 0 [(33,33,56),(33,33,66),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C276 (by decide +kernel)
private theorem C277 : cash [(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1153 : sieve roster 0 [(34,34,56),(34,34,68),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C277 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem C278 : cash [(36,32,56),(36,32,68),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1154 : sieve roster 0 [(36,32,56),(36,32,68),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C278 (by decide +kernel)
private theorem L8_1155 : sieve roster 0 [(36,36,56),(36,36,72),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem C279 : cash [(40,16,56),(40,32,72),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1156 : sieve roster 0 [(40,16,56),(40,32,72),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C279 (by decide +kernel)
private theorem L8_1157 : sieve roster 0 [(40,32,56),(40,32,72),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1158 : sieve roster 0 [(40,16,56),(40,40,80),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1159 : sieve roster 0 [(40,40,56),(40,40,80),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem C280 : cash [(32,32,56),(32,32,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1161 : sieve roster 0 [(32,32,56),(32,32,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C280 (by decide +kernel)
private theorem C281 : cash [(48,16,56),(32,32,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1162 : sieve roster 0 [(48,16,56),(32,32,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C281 (by decide +kernel)
private theorem C282 : cash [(32,32,56),(48,16,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1163 : sieve roster 0 [(32,32,56),(48,16,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C282 (by decide +kernel)
private theorem C283 : cash [(48,16,56),(48,16,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1164 : sieve roster 0 [(48,16,56),(48,16,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C283 (by decide +kernel)
private theorem C284 : cash [(48,8,56),(48,32,80),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1165 : sieve roster 0 [(48,8,56),(48,32,80),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C284 (by decide +kernel)
private theorem L8_1166 : sieve roster 0 [(48,32,56),(48,32,80),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1167 : sieve roster 0 [(48,8,56),(48,48,96),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem L8_1168 : sieve roster 0 [(48,48,56),(48,48,96),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem C285 : cash [(32,32,56),(16,8,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1169 : sieve roster 0 [(32,32,56),(16,8,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C285 (by decide +kernel)
private theorem C286 : cash [(32,24,56),(16,16,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1170 : sieve roster 0 [(32,24,56),(16,16,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C286 (by decide +kernel)
private theorem L8_1171 : sieve roster 0 [(32,32,56),(16,16,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem C287 : cash [(32,32,56),(32,16,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1176 : sieve roster 0 [(32,32,56),(32,16,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C287 (by decide +kernel)
private theorem C288 : cash [(48,16,56),(32,16,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1177 : sieve roster 0 [(48,16,56),(32,16,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C288 (by decide +kernel)
private theorem F233 : fee56 {0,1,2,4,8,16,32,64} 32 32 24 ≤ 5 := (cost_forced {0,1,2,4,8,16,32,64} 32 32 24).trans (by decide +kernel)
private theorem C289 : cash [(32,32,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F233
private theorem F234 : fee56 {0,1,2,4,8,16,24,32,64} 32 24 56 ≤ 11 := (cost_basic {0,1,2,4,8,16,24,32,64} 32 24 56).trans (by decide +kernel)
private theorem C290 : cash [(32,24,56),(32,32,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 44 := tab_cons (D:={0,1,2,4,8,16,24,32,64}) (by decide +kernel) C289 F234
private theorem L8_1178 : sieve roster 0 [(32,24,56),(32,32,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C290 (by decide +kernel)
private theorem F235 : fee56 {0,1,2,4,8,16,24,32,64} 32 32 56 ≤ 12 := (cost_basic {0,1,2,4,8,16,24,32,64} 32 32 56).trans (by decide +kernel)
private theorem C291 : cash [(32,32,56),(32,32,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,24,32,64}) (by decide +kernel) C289 F235
private theorem L8_1179 : sieve roster 0 [(32,32,56),(32,32,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C291 (by decide +kernel)
private theorem F236 : fee56 {0,1,2,4,8,16,32,64} 32 32 33 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,64} 32 32 33).trans (by decide +kernel)
private theorem C292 : cash [(32,32,33),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F236
private theorem F237 : fee56 {0,1,2,4,8,16,32,33,64} 32 32 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,32,33,64} 32 32 56).trans (by decide +kernel)
private theorem C293 : cash [(32,32,56),(32,32,33),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 44 := tab_cons (D:={0,1,2,4,8,16,32,33,64}) (by decide +kernel) C292 F237
private theorem L8_1185 : sieve roster 0 [(32,32,56),(32,32,33),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C293 (by decide +kernel)
private theorem F238 : fee56 {0,1,2,4,8,16,32,64} 32 32 34 ≤ 7 := (cost_forced {0,1,2,4,8,16,32,64} 32 32 34).trans (by decide +kernel)
private theorem C294 : cash [(32,32,34),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F238
private theorem F239 : fee56 {0,1,2,4,8,16,32,34,64} 32 32 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,32,34,64} 32 32 56).trans (by decide +kernel)
private theorem C295 : cash [(32,32,56),(32,32,34),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,32,34,64}) (by decide +kernel) C294 F239
private theorem L8_1186 : sieve roster 0 [(32,32,56),(32,32,34),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C295 (by decide +kernel)
private theorem F240 : fee56 {0,1,2,4,8,16,32,64} 32 32 36 ≤ 8 := (cost_forced {0,1,2,4,8,16,32,64} 32 32 36).trans (by decide +kernel)
private theorem C296 : cash [(32,32,36),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 36 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F240
private theorem F241 : fee56 {0,1,2,4,8,16,32,36,64} 32 32 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,32,36,64} 32 32 56).trans (by decide +kernel)
private theorem C297 : cash [(32,32,56),(32,32,36),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,32,36,64}) (by decide +kernel) C296 F241
private theorem L8_1187 : sieve roster 0 [(32,32,56),(32,32,36),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C297 (by decide +kernel)
private theorem F242 : fee56 {0,1,2,4,8,16,32,64} 32 32 40 ≤ 9 := (cost_forced {0,1,2,4,8,16,32,64} 32 32 40).trans (by decide +kernel)
private theorem C298 : cash [(32,32,40),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 37 := tab_cons (D:={0,1,2,4,8,16,32,64}) (by decide +kernel) C253 F242
private theorem F243 : fee56 {0,1,2,4,8,16,32,40,64} 32 32 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,32,40,64} 32 32 56).trans (by decide +kernel)
private theorem C299 : cash [(32,32,56),(32,32,40),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := tab_cons (D:={0,1,2,4,8,16,32,40,64}) (by decide +kernel) C298 F243
private theorem L8_1188 : sieve roster 0 [(32,32,56),(32,32,40),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C299 (by decide +kernel)
private theorem F244 : fee56 {0,1,2,4,8,16,32,40,64} 40 16 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,32,40,64} 40 16 56).trans (by decide +kernel)
private theorem C300 : cash [(40,16,56),(32,32,40),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := tab_cons (D:={0,1,2,4,8,16,32,40,64}) (by decide +kernel) C298 F244
private theorem L8_1189 : sieve roster 0 [(40,16,56),(32,32,40),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C300 (by decide +kernel)
private theorem L8_1190 : sieve roster 0 [(32,32,56),(32,32,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem C301 : cash [(48,8,56),(32,32,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1191 : sieve roster 0 [(48,8,56),(32,32,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C301 (by decide +kernel)
private theorem L8_1192 : sieve roster 0 [(48,16,56),(32,32,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
private theorem C302 : cash [(32,32,56),(64,8,72),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1193 : sieve roster 0 [(32,32,56),(64,8,72),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C302 (by decide +kernel)
private theorem C303 : cash [(32,32,56),(64,16,80),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 48 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1194 : sieve roster 0 [(32,32,56),(64,16,80),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C303 (by decide +kernel)
private theorem C304 : cash [(64,16,56),(64,16,80),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 48 := (tab_basic _).trans (by decide +kernel)
private theorem L8_1195 : sieve roster 0 [(64,16,56),(64,16,80),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C304 (by decide +kernel)
private theorem B92 : gpK [(32,32,56),(64,32,96),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 56 [(64,32,96),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem L8_1196 : sieve roster 0 [(32,32,56),(64,32,96),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_bad B92
private theorem C305 : cash [(64,32,96),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 39 := (tab_basic _).trans (by decide +kernel)
private theorem F245 : fee56 {0,1,2,4,8,16,32,64,96} 64 32 56 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,64,96} 64 32 56).trans (by decide +kernel)
private theorem C306 : cash [(64,32,56),(64,32,96),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,32,64,96}) (by decide +kernel) C305 F245
private theorem L8_1197 : sieve roster 0 [(64,32,56),(64,32,96),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C306 (by decide +kernel)
private theorem B93 : gpK [(32,32,56),(64,64,128),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 32 32 56 [(64,64,128),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
private theorem L8_1198 : sieve roster 0 [(32,32,56),(64,64,128),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_bad B93
private theorem C307 : cash [(64,64,128),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 40 := (tab_basic _).trans (by decide +kernel)
private theorem F246 : fee56 {0,1,2,4,8,16,32,64,128} 64 64 56 ≤ 6 := (cost_forced {0,1,2,4,8,16,32,64,128} 64 64 56).trans (by decide +kernel)
private theorem C308 : cash [(64,64,56),(64,64,128),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,32,64,128}) (by decide +kernel) C307 F246
private theorem L8_1199 : sieve roster 0 [(64,64,56),(64,64,128),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C308 (by decide +kernel)
private theorem T7_2923 : sieve roster 1 [(32,32,64),(8,2,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,64}) (ds:=[0,1,2,4,8,10,16,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2932 : sieve roster 1 [(16,16,28),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2933 : sieve roster 1 [(32,12,44),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,44}) (ds:=[0,1,2,4,8,12,16,32,44]) (mx:=44) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2934 : sieve roster 1 [(32,16,48),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2935 : sieve roster 1 [(32,32,64),(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2937 : sieve roster 1 [(32,16,48),(8,8,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,48}) (ds:=[0,1,2,4,8,9,16,32,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2938 : sieve roster 1 [(32,32,64),(8,8,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,64}) (ds:=[0,1,2,4,8,9,16,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2944 : sieve roster 1 [(16,16,26),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,32}) (ds:=[0,1,2,4,8,10,16,26,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2945 : sieve roster 1 [(32,10,42),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,42}) (ds:=[0,1,2,4,8,10,16,32,42]) (mx:=42) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2946 : sieve roster 1 [(32,16,48),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,48}) (ds:=[0,1,2,4,8,10,16,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2947 : sieve roster 1 [(32,32,64),(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,64}) (ds:=[0,1,2,4,8,10,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2962 : sieve roster 1 [(16,12,28),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2971 : sieve roster 1 [(16,16,24),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1023
private theorem T7_2972 : sieve roster 1 [(16,16,28),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2973 : sieve roster 1 [(32,8,40),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,40}) (ds:=[0,1,2,4,8,12,16,32,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2974 : sieve roster 1 [(32,12,44),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,44}) (ds:=[0,1,2,4,8,12,16,32,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2975 : sieve roster 1 [(32,16,48),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_2976 : sieve roster 1 [(32,32,64),(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3035 : sieve roster 1 [(32,32,64),(16,1,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,64}) (ds:=[0,1,2,4,8,16,17,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3038 : sieve roster 1 [(32,18,50),(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,50}) (ds:=[0,1,2,4,8,16,18,32,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3039 : sieve roster 1 [(32,32,64),(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,64}) (ds:=[0,1,2,4,8,16,18,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3040 : sieve roster 1 [(20,16,36),(16,4,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,36}) (ds:=[0,1,2,4,8,16,20,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3041 : sieve roster 1 [(20,20,40),(16,4,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3042 : sieve roster 1 [(32,8,40),(16,4,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3043 : sieve roster 1 [(32,16,48),(16,4,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,48}) (ds:=[0,1,2,4,8,16,20,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3044 : sieve roster 1 [(32,20,52),(16,4,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,52}) (ds:=[0,1,2,4,8,16,20,32,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3045 : sieve roster 1 [(32,32,64),(16,4,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,64}) (ds:=[0,1,2,4,8,16,20,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3052 : sieve roster 1 [(16,16,20),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,32}) (ds:=[0,1,2,4,8,16,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3053 : sieve roster 1 [(16,16,21),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,21,24,32}) (ds:=[0,1,2,4,8,16,21,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3054 : sieve roster 1 [(16,16,22),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,22,24,32}) (ds:=[0,1,2,4,8,16,22,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3055 : sieve roster 1 [(16,16,23),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,23,24,32}) (ds:=[0,1,2,4,8,16,23,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3056 : sieve roster 1 [(16,16,25),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,25,32}) (ds:=[0,1,2,4,8,16,24,25,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3057 : sieve roster 1 [(16,16,26),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,32}) (ds:=[0,1,2,4,8,16,24,26,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3058 : sieve roster 1 [(16,16,27),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,27,32}) (ds:=[0,1,2,4,8,16,24,27,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3059 : sieve roster 1 [(16,16,28),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3060 : sieve roster 1 [(16,16,29),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3061 : sieve roster 1 [(16,16,30),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3062 : sieve roster 1 [(16,16,31),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3076 : sieve roster 1 [(24,8,28),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3077 : sieve roster 1 [(24,8,29),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3078 : sieve roster 1 [(24,8,30),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3079 : sieve roster 1 [(24,8,31),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3080 : sieve roster 1 [(24,16,40),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3081 : sieve roster 1 [(24,24,48),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3082 : sieve roster 1 [(32,4,36),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,36}) (ds:=[0,1,2,4,8,16,24,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3083 : sieve roster 1 [(32,8,40),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3084 : sieve roster 1 [(32,16,48),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3085 : sieve roster 1 [(32,24,56),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,56}) (ds:=[0,1,2,4,8,16,24,32,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,17),(32,24,18),(32,24,19),(32,24,20),(32,24,21),(32,24,22),(32,24,23),(32,24,25),(32,24,26),(32,24,27),(32,24,28),(32,24,29),(32,24,30),(32,24,31),(32,24,33),(32,24,34),(32,24,35),(32,24,36),(32,24,37),(32,24,38),(32,24,39),(32,24,40),(32,24,41),(32,24,42),(32,24,43),(32,24,44),(32,24,45),(32,24,46),(32,24,47),(32,24,48),(32,24,49),(32,24,50),(32,24,51),(32,24,52),(32,24,53),(32,24,54),(32,24,55)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_1027
  · exact L8_1028
  · exact L8_1029
  · exact L8_1030
  · exact L8_1031
  · exact L8_1032
  · exact L8_1033
  · exact L8_1034
  · exact L8_1035
  · exact L8_1036
  · exact L8_1037
  · exact L8_1038
  · exact L8_1039
  · exact L8_1040
  · exact L8_1041
  · exact L8_1042
  · exact L8_1043
  · exact L8_1044
  · exact L8_1045
  · exact L8_1046
  · exact L8_1047
  · exact L8_1048
  · exact L8_1049
  · exact L8_1050
  · exact L8_1051
  · exact L8_1052
  · exact L8_1053
  · exact L8_1054
  · exact L8_1055
  · exact L8_1056
  · exact L8_1057
  · exact L8_1058
  · exact L8_1059
  · exact L8_1060
  · exact L8_1061
  · exact L8_1062
  · exact L8_1063
private theorem T7_3086 : sieve roster 1 [(32,32,64),(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,64}) (ds:=[0,1,2,4,8,16,24,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1064
  · exact L8_1065
private theorem T7_3089 : sieve roster 1 [(32,32,64),(16,16,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,64}) (ds:=[0,1,2,4,8,9,16,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3097 : sieve roster 1 [(32,16,48),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,48}) (ds:=[0,1,2,4,8,10,16,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3098 : sieve roster 1 [(32,32,64),(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,64}) (ds:=[0,1,2,4,8,10,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3130 : sieve roster 1 [(32,16,48),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3131 : sieve roster 1 [(32,32,64),(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3235 : sieve roster 1 [(17,17,34),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,34}) (ds:=[0,1,2,4,8,16,17,32,34]) (mx:=34) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3239 : sieve roster 1 [(32,16,48),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,48}) (ds:=[0,1,2,4,8,16,17,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3240 : sieve roster 1 [(32,17,49),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,49}) (ds:=[0,1,2,4,8,16,17,32,49]) (mx:=49) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3241 : sieve roster 1 [(32,32,64),(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,64}) (ds:=[0,1,2,4,8,16,17,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3263 : sieve roster 1 [(18,16,34),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,34}) (ds:=[0,1,2,4,8,16,18,32,34]) (mx:=34) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3264 : sieve roster 1 [(18,18,36),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,36}) (ds:=[0,1,2,4,8,16,18,32,36]) (mx:=36) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3267 : sieve roster 1 [(32,8,40),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,40}) (ds:=[0,1,2,4,8,16,18,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3268 : sieve roster 1 [(32,16,48),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,48}) (ds:=[0,1,2,4,8,16,18,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3269 : sieve roster 1 [(32,18,50),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,50}) (ds:=[0,1,2,4,8,16,18,32,50]) (mx:=50) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3270 : sieve roster 1 [(32,32,64),(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,64}) (ds:=[0,1,2,4,8,16,18,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3282 : sieve roster 1 [(16,16,24),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,32}) (ds:=[0,1,2,4,8,16,20,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1085
private theorem T7_3291 : sieve roster 1 [(20,8,28),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,32}) (ds:=[0,1,2,4,8,16,20,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3292 : sieve roster 1 [(20,16,36),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,36}) (ds:=[0,1,2,4,8,16,20,32,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1086
private theorem T7_3293 : sieve roster 1 [(20,20,40),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1087
private theorem T7_3295 : sieve roster 1 [(32,4,36),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,36}) (ds:=[0,1,2,4,8,16,20,32,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3296 : sieve roster 1 [(32,8,40),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3297 : sieve roster 1 [(32,16,48),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,48}) (ds:=[0,1,2,4,8,16,20,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3298 : sieve roster 1 [(32,20,52),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,52}) (ds:=[0,1,2,4,8,16,20,32,52]) (mx:=52) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3299 : sieve roster 1 [(32,32,64),(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,64}) (ds:=[0,1,2,4,8,16,20,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3307 : sieve roster 1 [(16,8,20),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,32}) (ds:=[0,1,2,4,8,16,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3308 : sieve roster 1 [(16,8,21),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,21,24,32}) (ds:=[0,1,2,4,8,16,21,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3309 : sieve roster 1 [(16,8,22),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,22,24,32}) (ds:=[0,1,2,4,8,16,22,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3310 : sieve roster 1 [(16,8,23),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,23,24,32}) (ds:=[0,1,2,4,8,16,23,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3316 : sieve roster 1 [(16,16,18),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,32}) (ds:=[0,1,2,4,8,16,18,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1092
private theorem T7_3317 : sieve roster 1 [(16,16,19),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,19,24,32}) (ds:=[0,1,2,4,8,16,19,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1093
private theorem T7_3318 : sieve roster 1 [(16,16,20),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,32}) (ds:=[0,1,2,4,8,16,20,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1094
private theorem T7_3319 : sieve roster 1 [(16,16,21),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,21,24,32}) (ds:=[0,1,2,4,8,16,21,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1095
private theorem T7_3320 : sieve roster 1 [(16,16,22),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,22,24,32}) (ds:=[0,1,2,4,8,16,22,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1096
private theorem T7_3321 : sieve roster 1 [(16,16,23),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,23,24,32}) (ds:=[0,1,2,4,8,16,23,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1097
private theorem T7_3322 : sieve roster 1 [(16,16,25),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,25,32}) (ds:=[0,1,2,4,8,16,24,25,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3323 : sieve roster 1 [(16,16,26),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,32}) (ds:=[0,1,2,4,8,16,24,26,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3324 : sieve roster 1 [(16,16,27),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,27,32}) (ds:=[0,1,2,4,8,16,24,27,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3325 : sieve roster 1 [(16,16,28),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3326 : sieve roster 1 [(16,16,29),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3327 : sieve roster 1 [(16,16,30),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3328 : sieve roster 1 [(16,16,31),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3329 : sieve roster 1 [(24,4,28),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3342 : sieve roster 1 [(24,8,26),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,32}) (ds:=[0,1,2,4,8,16,24,26,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3343 : sieve roster 1 [(24,8,27),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,27,32}) (ds:=[0,1,2,4,8,16,24,27,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3344 : sieve roster 1 [(24,8,28),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3345 : sieve roster 1 [(24,8,29),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3346 : sieve roster 1 [(24,8,30),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3347 : sieve roster 1 [(24,8,31),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3348 : sieve roster 1 [(24,16,40),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3349 : sieve roster 1 [(24,24,48),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1108
private theorem T7_3351 : sieve roster 1 [(32,4,36),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,36}) (ds:=[0,1,2,4,8,16,24,32,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3352 : sieve roster 1 [(32,8,40),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3353 : sieve roster 1 [(32,16,48),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1109
private theorem T7_3354 : sieve roster 1 [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,56}) (ds:=[0,1,2,4,8,16,24,32,56]) (mx:=56) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48),(32,16,48),(32,24,15),(32,24,17),(32,24,18),(32,24,19),(32,24,20),(32,24,21),(32,24,22),(32,24,23),(32,24,25),(32,24,26),(32,24,27),(32,24,28),(32,24,29),(32,24,30),(32,24,31),(32,24,33),(32,24,34),(32,24,35),(32,24,36),(32,24,37),(32,24,38),(32,24,39),(32,24,40),(32,24,41),(32,24,42),(32,24,43),(32,24,44),(32,24,45),(32,24,46),(32,24,47),(32,24,48),(32,24,49),(32,24,50),(32,24,51),(32,24,52),(32,24,53),(32,24,54),(32,24,55)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_1110
  · exact L8_1111
  · exact L8_1112
  · exact L8_1113
  · exact L8_1114
  · exact L8_1115
  · exact L8_1116
  · exact L8_1117
  · exact L8_1118
  · exact L8_1119
  · exact L8_1120
  · exact L8_1121
  · exact L8_1122
  · exact L8_1123
  · exact L8_1124
  · exact L8_1125
  · exact L8_1126
  · exact L8_1127
  · exact L8_1128
  · exact L8_1129
  · exact L8_1130
  · exact L8_1131
  · exact L8_1132
  · exact L8_1133
  · exact L8_1134
  · exact L8_1135
  · exact L8_1136
  · exact L8_1137
  · exact L8_1138
  · exact L8_1139
  · exact L8_1140
  · exact L8_1141
  · exact L8_1142
  · exact L8_1143
  · exact L8_1144
  · exact L8_1145
  · exact L8_1146
  · exact L8_1147
  · exact L8_1148
  · exact L8_1149
private theorem T7_3355 : sieve roster 1 [(32,32,64),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,64}) (ds:=[0,1,2,4,8,16,24,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1150
  · exact L8_1151
private theorem T7_3358 : sieve roster 1 [(33,32,65),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,33,65}) (ds:=[0,1,2,4,8,16,32,33,65]) (mx:=65) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3359 : sieve roster 1 [(33,33,66),(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,33,66}) (ds:=[0,1,2,4,8,16,32,33,66]) (mx:=66) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(33,33,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1152
private theorem T7_3361 : sieve roster 1 [(32,32,64),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,64}) (ds:=[0,1,2,4,8,16,32,34,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3363 : sieve roster 1 [(34,16,50),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,50}) (ds:=[0,1,2,4,8,16,32,34,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3364 : sieve roster 1 [(34,32,66),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,66}) (ds:=[0,1,2,4,8,16,32,34,66]) (mx:=66) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3365 : sieve roster 1 [(34,34,68),(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,68}) (ds:=[0,1,2,4,8,16,32,34,68]) (mx:=68) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(34,34,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1153
private theorem T7_3376 : sieve roster 1 [(16,16,24),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,36}) (ds:=[0,1,2,4,8,16,24,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3384 : sieve roster 1 [(32,8,40),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,40}) (ds:=[0,1,2,4,8,16,32,36,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3385 : sieve roster 1 [(32,16,48),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,48}) (ds:=[0,1,2,4,8,16,32,36,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3386 : sieve roster 1 [(32,32,64),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,64}) (ds:=[0,1,2,4,8,16,32,36,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3387 : sieve roster 1 [(36,4,40),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,40}) (ds:=[0,1,2,4,8,16,32,36,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3388 : sieve roster 1 [(36,8,44),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,44}) (ds:=[0,1,2,4,8,16,32,36,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3389 : sieve roster 1 [(36,16,52),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,52}) (ds:=[0,1,2,4,8,16,32,36,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3390 : sieve roster 1 [(36,32,68),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,68}) (ds:=[0,1,2,4,8,16,32,36,68]) (mx:=68) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1154
private theorem T7_3391 : sieve roster 1 [(36,36,72),(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,72}) (ds:=[0,1,2,4,8,16,32,36,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,36,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1155
private theorem T7_3392 : sieve roster 1 [(16,8,24),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3400 : sieve roster 1 [(16,16,20),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3404 : sieve roster 1 [(16,16,24),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3412 : sieve roster 1 [(32,4,36),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,40}) (ds:=[0,1,2,4,8,16,32,36,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3433 : sieve roster 1 [(32,8,34),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,40}) (ds:=[0,1,2,4,8,16,32,34,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3435 : sieve roster 1 [(32,8,36),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,40}) (ds:=[0,1,2,4,8,16,32,36,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3439 : sieve roster 1 [(32,16,48),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,48}) (ds:=[0,1,2,4,8,16,32,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3440 : sieve roster 1 [(32,32,64),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,64}) (ds:=[0,1,2,4,8,16,32,40,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3442 : sieve roster 1 [(40,4,44),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,44}) (ds:=[0,1,2,4,8,16,32,40,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3443 : sieve roster 1 [(40,8,48),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,48}) (ds:=[0,1,2,4,8,16,32,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3444 : sieve roster 1 [(40,16,56),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,56}) (ds:=[0,1,2,4,8,16,32,40,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3445 : sieve roster 1 [(40,32,72),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,72}) (ds:=[0,1,2,4,8,16,32,40,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56),(40,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1156
  · exact L8_1157
private theorem T7_3446 : sieve roster 1 [(40,40,80),(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,80}) (ds:=[0,1,2,4,8,16,32,40,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56),(40,40,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1158
  · exact L8_1159
private theorem T7_3448 : sieve roster 1 [(8,8,12),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3452 : sieve roster 1 [(16,4,20),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,48}) (ds:=[0,1,2,4,8,16,20,32,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3453 : sieve roster 1 [(16,8,24),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3460 : sieve roster 1 [(16,16,18),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,48}) (ds:=[0,1,2,4,8,16,18,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3462 : sieve roster 1 [(16,16,20),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,48}) (ds:=[0,1,2,4,8,16,20,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3466 : sieve roster 1 [(16,16,24),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3475 : sieve roster 1 [(32,4,36),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,48}) (ds:=[0,1,2,4,8,16,32,36,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3476 : sieve roster 1 [(32,8,40),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,48}) (ds:=[0,1,2,4,8,16,32,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3497 : sieve roster 1 [(32,16,33),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,33,48}) (ds:=[0,1,2,4,8,16,32,33,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3498 : sieve roster 1 [(32,16,34),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,48}) (ds:=[0,1,2,4,8,16,32,34,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3500 : sieve roster 1 [(32,16,36),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,48}) (ds:=[0,1,2,4,8,16,32,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3504 : sieve roster 1 [(32,16,40),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,48}) (ds:=[0,1,2,4,8,16,32,40,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3512 : sieve roster 1 [(32,32,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,64}) (ds:=[0,1,2,4,8,16,32,48,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(48,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1161
  · exact L8_1162
private theorem T7_3514 : sieve roster 1 [(48,2,50),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,50}) (ds:=[0,1,2,4,8,16,32,48,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3515 : sieve roster 1 [(48,4,52),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,52}) (ds:=[0,1,2,4,8,16,32,48,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3516 : sieve roster 1 [(48,8,56),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,56}) (ds:=[0,1,2,4,8,16,32,48,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3517 : sieve roster 1 [(48,16,64),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,64}) (ds:=[0,1,2,4,8,16,32,48,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(48,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1163
  · exact L8_1164
private theorem T7_3518 : sieve roster 1 [(48,32,80),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,80}) (ds:=[0,1,2,4,8,16,32,48,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56),(48,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1165
  · exact L8_1166
private theorem T7_3519 : sieve roster 1 [(48,48,96),(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,96}) (ds:=[0,1,2,4,8,16,32,48,96]) (mx:=96) (k:=39) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56),(48,48,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1167
  · exact L8_1168
private theorem T7_3520 : sieve roster 1 [(8,4,12),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3521 : sieve roster 1 [(8,8,10),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,64}) (ds:=[0,1,2,4,8,10,16,32,64]) (mx:=64) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3523 : sieve roster 1 [(8,8,12),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3528 : sieve roster 1 [(16,4,20),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,64}) (ds:=[0,1,2,4,8,16,20,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3529 : sieve roster 1 [(16,8,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,64}) (ds:=[0,1,2,4,8,16,24,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1169
private theorem T7_3536 : sieve roster 1 [(16,16,17),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,64}) (ds:=[0,1,2,4,8,16,17,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3537 : sieve roster 1 [(16,16,18),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,64}) (ds:=[0,1,2,4,8,16,18,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3539 : sieve roster 1 [(16,16,20),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,64}) (ds:=[0,1,2,4,8,16,20,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3543 : sieve roster 1 [(16,16,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,64}) (ds:=[0,1,2,4,8,16,24,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1170
  · exact L8_1171
private theorem T7_3552 : sieve roster 1 [(32,2,34),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,64}) (ds:=[0,1,2,4,8,16,32,34,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3553 : sieve roster 1 [(32,4,36),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,64}) (ds:=[0,1,2,4,8,16,32,36,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3554 : sieve roster 1 [(32,8,40),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,64}) (ds:=[0,1,2,4,8,16,32,40,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3555 : sieve roster 1 [(32,16,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,64}) (ds:=[0,1,2,4,8,16,32,48,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(48,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1176
  · exact L8_1177
private theorem T7_3558 : sieve roster 1 [(32,32,12),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3562 : sieve roster 1 [(32,32,17),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,64}) (ds:=[0,1,2,4,8,16,17,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3563 : sieve roster 1 [(32,32,18),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,64}) (ds:=[0,1,2,4,8,16,18,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3565 : sieve roster 1 [(32,32,20),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,64}) (ds:=[0,1,2,4,8,16,20,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3569 : sieve roster 1 [(32,32,24),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,64}) (ds:=[0,1,2,4,8,16,24,32,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1178
  · exact L8_1179
private theorem T7_3577 : sieve roster 1 [(32,32,33),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,33,64}) (ds:=[0,1,2,4,8,16,32,33,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1185
private theorem T7_3578 : sieve roster 1 [(32,32,34),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34,64}) (ds:=[0,1,2,4,8,16,32,34,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1186
private theorem T7_3579 : sieve roster 1 [(32,32,36),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36,64}) (ds:=[0,1,2,4,8,16,32,36,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1187
private theorem T7_3580 : sieve roster 1 [(32,32,40),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40,64}) (ds:=[0,1,2,4,8,16,32,40,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1188
  · exact L8_1189
private theorem T7_3581 : sieve roster 1 [(32,32,48),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48,64}) (ds:=[0,1,2,4,8,16,32,48,64]) (mx:=64) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(48,8,56),(48,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact L8_1190
  · exact L8_1191
  · exact L8_1192
private theorem T7_3582 : sieve roster 1 [(64,1,65),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64,65}) (ds:=[0,1,2,4,8,16,32,64,65]) (mx:=65) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3583 : sieve roster 1 [(64,2,66),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64,66}) (ds:=[0,1,2,4,8,16,32,64,66]) (mx:=66) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3584 : sieve roster 1 [(64,4,68),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64,68}) (ds:=[0,1,2,4,8,16,32,64,68]) (mx:=68) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
private theorem T7_3585 : sieve roster 1 [(64,8,72),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64,72}) (ds:=[0,1,2,4,8,16,32,64,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1193
private theorem T7_3586 : sieve roster 1 [(64,16,80),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64,80}) (ds:=[0,1,2,4,8,16,32,64,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(64,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1194
  · exact L8_1195
private theorem T7_3587 : sieve roster 1 [(64,32,96),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64,96}) (ds:=[0,1,2,4,8,16,32,64,96]) (mx:=96) (k:=39) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(64,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1196
  · exact L8_1197
private theorem T7_3588 : sieve roster 1 [(64,64,128),(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64,128}) (ds:=[0,1,2,4,8,16,32,64,128]) (mx:=128) (k:=40) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,56),(64,64,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1198
  · exact L8_1199
private theorem T6_730 : sieve roster 2 [(8,2,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32}) (ds:=[0,1,2,4,8,10,16,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2922
  · exact T7_2923
private theorem T6_731 : sieve roster 2 [(8,4,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2924
  · exact T7_2925
  · exact T7_2926
  · exact T7_2927
  · exact T7_2928
  · exact T7_2929
  · exact T7_2930
  · exact T7_2931
  · exact T7_2932
  · exact T7_2933
  · exact T7_2934
  · exact T7_2935
private theorem T6_733 : sieve roster 2 [(8,8,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32}) (ds:=[0,1,2,4,8,9,16,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2937
  · exact T7_2938
private theorem T6_734 : sieve roster 2 [(8,8,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32}) (ds:=[0,1,2,4,8,10,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,24),(16,16,26),(32,10,42),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2939
  · exact T7_2940
  · exact T7_2941
  · exact T7_2942
  · exact T7_2943
  · exact T7_2944
  · exact T7_2945
  · exact T7_2946
  · exact T7_2947
private theorem T6_736 : sieve roster 2 [(8,8,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,8,40),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2962
  · exact T7_2963
  · exact T7_2964
  · exact T7_2965
  · exact T7_2966
  · exact T7_2967
  · exact T7_2968
  · exact T7_2969
  · exact T7_2970
  · exact T7_2971
  · exact T7_2972
  · exact T7_2973
  · exact T7_2974
  · exact T7_2975
  · exact T7_2976
private theorem T6_740 : sieve roster 2 [(16,1,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32}) (ds:=[0,1,2,4,8,16,17,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,17,49),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_3034
  · exact T7_3035
private theorem T6_741 : sieve roster 2 [(16,2,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32}) (ds:=[0,1,2,4,8,16,18,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(32,16,48),(32,18,50),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_3036
  · exact T7_3037
  · exact T7_3038
  · exact T7_3039
private theorem T6_742 : sieve roster 2 [(16,4,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32}) (ds:=[0,1,2,4,8,16,20,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40),(32,8,40),(32,16,48),(32,20,52),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3040
  · exact T7_3041
  · exact T7_3042
  · exact T7_3043
  · exact T7_3044
  · exact T7_3045
private theorem T6_743 : sieve roster 2 [(16,8,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32}) (ds:=[0,1,2,4,8,16,24,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(24,8,13),(24,8,14),(24,8,15),(24,8,17),(24,8,18),(24,8,19),(24,8,20),(24,8,21),(24,8,22),(24,8,23),(24,8,25),(24,8,26),(24,8,27),(24,8,28),(24,8,29),(24,8,30),(24,8,31),(24,16,40),(24,24,48),(32,4,36),(32,8,40),(32,16,48),(32,24,56),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3046
  · exact T7_3047
  · exact T7_3048
  · exact T7_3049
  · exact T7_3050
  · exact T7_3051
  · exact T7_3052
  · exact T7_3053
  · exact T7_3054
  · exact T7_3055
  · exact T7_3056
  · exact T7_3057
  · exact T7_3058
  · exact T7_3059
  · exact T7_3060
  · exact T7_3061
  · exact T7_3062
  · exact T7_3063
  · exact T7_3064
  · exact T7_3065
  · exact T7_3066
  · exact T7_3067
  · exact T7_3068
  · exact T7_3069
  · exact T7_3070
  · exact T7_3071
  · exact T7_3072
  · exact T7_3073
  · exact T7_3074
  · exact T7_3075
  · exact T7_3076
  · exact T7_3077
  · exact T7_3078
  · exact T7_3079
  · exact T7_3080
  · exact T7_3081
  · exact T7_3082
  · exact T7_3083
  · exact T7_3084
  · exact T7_3085
  · exact T7_3086
private theorem T6_745 : sieve roster 2 [(16,16,9),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32}) (ds:=[0,1,2,4,8,9,16,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_3088
  · exact T7_3089
private theorem T6_746 : sieve roster 2 [(16,16,10),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32}) (ds:=[0,1,2,4,8,10,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,24),(16,16,26),(32,10,42),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3090
  · exact T7_3091
  · exact T7_3092
  · exact T7_3093
  · exact T7_3094
  · exact T7_3095
  · exact T7_3096
  · exact T7_3097
  · exact T7_3098
private theorem T6_748 : sieve roster 2 [(16,16,12),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(16,8,24),(16,12,28),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,4,36),(32,8,40),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3113
  · exact T7_3114
  · exact T7_3115
  · exact T7_3116
  · exact T7_3117
  · exact T7_3118
  · exact T7_3119
  · exact T7_3120
  · exact T7_3121
  · exact T7_3122
  · exact T7_3123
  · exact T7_3124
  · exact T7_3125
  · exact T7_3126
  · exact T7_3127
  · exact T7_3128
  · exact T7_3129
  · exact T7_3130
  · exact T7_3131
private theorem T6_752 : sieve roster 2 [(16,16,17),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32}) (ds:=[0,1,2,4,8,16,17,32]) (mx:=32) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(17,4,21),(17,8,25),(17,16,33),(17,17,34),(32,2,34),(32,4,36),(32,8,40),(32,16,48),(32,17,49),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3213
  · exact T7_3214
  · exact T7_3215
  · exact T7_3216
  · exact T7_3217
  · exact T7_3218
  · exact T7_3219
  · exact T7_3220
  · exact T7_3221
  · exact T7_3222
  · exact T7_3223
  · exact T7_3224
  · exact T7_3225
  · exact T7_3226
  · exact T7_3227
  · exact T7_3228
  · exact T7_3229
  · exact T7_3230
  · exact T7_3231
  · exact T7_3232
  · exact T7_3233
  · exact T7_3234
  · exact T7_3235
  · exact T7_3236
  · exact T7_3237
  · exact T7_3238
  · exact T7_3239
  · exact T7_3240
  · exact T7_3241
private theorem T6_753 : sieve roster 2 [(16,16,18),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32}) (ds:=[0,1,2,4,8,16,18,32]) (mx:=32) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(18,4,22),(18,8,26),(18,16,34),(18,18,36),(32,2,34),(32,4,36),(32,8,40),(32,16,48),(32,18,50),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3242
  · exact T7_3243
  · exact T7_3244
  · exact T7_3245
  · exact T7_3246
  · exact T7_3247
  · exact T7_3248
  · exact T7_3249
  · exact T7_3250
  · exact T7_3251
  · exact T7_3252
  · exact T7_3253
  · exact T7_3254
  · exact T7_3255
  · exact T7_3256
  · exact T7_3257
  · exact T7_3258
  · exact T7_3259
  · exact T7_3260
  · exact T7_3261
  · exact T7_3262
  · exact T7_3263
  · exact T7_3264
  · exact T7_3265
  · exact T7_3266
  · exact T7_3267
  · exact T7_3268
  · exact T7_3269
  · exact T7_3270
private theorem T6_754 : sieve roster 2 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32}) (ds:=[0,1,2,4,8,16,20,32]) (mx:=32) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(20,4,24),(20,8,28),(20,16,36),(20,20,40),(32,2,34),(32,4,36),(32,8,40),(32,16,48),(32,20,52),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3271
  · exact T7_3272
  · exact T7_3273
  · exact T7_3274
  · exact T7_3275
  · exact T7_3276
  · exact T7_3277
  · exact T7_3278
  · exact T7_3279
  · exact T7_3280
  · exact T7_3281
  · exact T7_3282
  · exact T7_3283
  · exact T7_3284
  · exact T7_3285
  · exact T7_3286
  · exact T7_3287
  · exact T7_3288
  · exact T7_3289
  · exact T7_3290
  · exact T7_3291
  · exact T7_3292
  · exact T7_3293
  · exact T7_3294
  · exact T7_3295
  · exact T7_3296
  · exact T7_3297
  · exact T7_3298
  · exact T7_3299
private theorem T6_755 : sieve roster 2 [(16,16,24),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32}) (ds:=[0,1,2,4,8,16,24,32]) (mx:=32) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,12),(16,8,13),(16,8,14),(16,8,15),(16,8,17),(16,8,18),(16,8,19),(16,8,20),(16,8,21),(16,8,22),(16,8,23),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(24,4,28),(24,8,12),(24,8,13),(24,8,14),(24,8,15),(24,8,17),(24,8,18),(24,8,19),(24,8,20),(24,8,21),(24,8,22),(24,8,23),(24,8,25),(24,8,26),(24,8,27),(24,8,28),(24,8,29),(24,8,30),(24,8,31),(24,16,40),(24,24,48),(32,2,34),(32,4,36),(32,8,40),(32,16,48),(32,24,56),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3300
  · exact T7_3301
  · exact T7_3302
  · exact T7_3303
  · exact T7_3304
  · exact T7_3305
  · exact T7_3306
  · exact T7_3307
  · exact T7_3308
  · exact T7_3309
  · exact T7_3310
  · exact T7_3311
  · exact T7_3312
  · exact T7_3313
  · exact T7_3314
  · exact T7_3315
  · exact T7_3316
  · exact T7_3317
  · exact T7_3318
  · exact T7_3319
  · exact T7_3320
  · exact T7_3321
  · exact T7_3322
  · exact T7_3323
  · exact T7_3324
  · exact T7_3325
  · exact T7_3326
  · exact T7_3327
  · exact T7_3328
  · exact T7_3329
  · exact T7_3330
  · exact T7_3331
  · exact T7_3332
  · exact T7_3333
  · exact T7_3334
  · exact T7_3335
  · exact T7_3336
  · exact T7_3337
  · exact T7_3338
  · exact T7_3339
  · exact T7_3340
  · exact T7_3341
  · exact T7_3342
  · exact T7_3343
  · exact T7_3344
  · exact T7_3345
  · exact T7_3346
  · exact T7_3347
  · exact T7_3348
  · exact T7_3349
  · exact T7_3350
  · exact T7_3351
  · exact T7_3352
  · exact T7_3353
  · exact T7_3354
  · exact T7_3355
private theorem T6_756 : sieve roster 2 [(32,1,33),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,33}) (ds:=[0,1,2,4,8,16,32,33]) (mx:=33) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,32,64),(33,16,49),(33,32,65),(33,33,66)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_3356
  · exact T7_3357
  · exact T7_3358
  · exact T7_3359
private theorem T6_757 : sieve roster 2 [(32,2,34),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,34}) (ds:=[0,1,2,4,8,16,32,34]) (mx:=34) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,16,48),(32,32,64),(34,8,42),(34,16,50),(34,32,66),(34,34,68)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3360
  · exact T7_3361
  · exact T7_3362
  · exact T7_3363
  · exact T7_3364
  · exact T7_3365
private theorem T6_758 : sieve roster 2 [(32,4,36),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,36}) (ds:=[0,1,2,4,8,16,32,36]) (mx:=36) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(32,8,40),(32,16,48),(32,32,64),(36,4,40),(36,8,44),(36,16,52),(36,32,68),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3366
  · exact T7_3367
  · exact T7_3368
  · exact T7_3369
  · exact T7_3370
  · exact T7_3371
  · exact T7_3372
  · exact T7_3373
  · exact T7_3374
  · exact T7_3375
  · exact T7_3376
  · exact T7_3377
  · exact T7_3378
  · exact T7_3379
  · exact T7_3380
  · exact T7_3381
  · exact T7_3382
  · exact T7_3383
  · exact T7_3384
  · exact T7_3385
  · exact T7_3386
  · exact T7_3387
  · exact T7_3388
  · exact T7_3389
  · exact T7_3390
  · exact T7_3391
private theorem T6_759 : sieve roster 2 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,40}) (ds:=[0,1,2,4,8,16,32,40]) (mx:=40) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(32,4,36),(32,8,12),(32,8,13),(32,8,14),(32,8,15),(32,8,17),(32,8,18),(32,8,19),(32,8,20),(32,8,21),(32,8,22),(32,8,23),(32,8,24),(32,8,25),(32,8,26),(32,8,27),(32,8,28),(32,8,29),(32,8,30),(32,8,31),(32,8,33),(32,8,34),(32,8,35),(32,8,36),(32,8,37),(32,8,38),(32,8,39),(32,16,48),(32,32,64),(40,2,42),(40,4,44),(40,8,48),(40,16,56),(40,32,72),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3392
  · exact T7_3393
  · exact T7_3394
  · exact T7_3395
  · exact T7_3396
  · exact T7_3397
  · exact T7_3398
  · exact T7_3399
  · exact T7_3400
  · exact T7_3401
  · exact T7_3402
  · exact T7_3403
  · exact T7_3404
  · exact T7_3405
  · exact T7_3406
  · exact T7_3407
  · exact T7_3408
  · exact T7_3409
  · exact T7_3410
  · exact T7_3411
  · exact T7_3412
  · exact T7_3413
  · exact T7_3414
  · exact T7_3415
  · exact T7_3416
  · exact T7_3417
  · exact T7_3418
  · exact T7_3419
  · exact T7_3420
  · exact T7_3421
  · exact T7_3422
  · exact T7_3423
  · exact T7_3424
  · exact T7_3425
  · exact T7_3426
  · exact T7_3427
  · exact T7_3428
  · exact T7_3429
  · exact T7_3430
  · exact T7_3431
  · exact T7_3432
  · exact T7_3433
  · exact T7_3434
  · exact T7_3435
  · exact T7_3436
  · exact T7_3437
  · exact T7_3438
  · exact T7_3439
  · exact T7_3440
  · exact T7_3441
  · exact T7_3442
  · exact T7_3443
  · exact T7_3444
  · exact T7_3445
  · exact T7_3446
private theorem T6_760 : sieve roster 2 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,48}) (ds:=[0,1,2,4,8,16,32,48]) (mx:=48) (k:=27) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(16,4,20),(16,8,24),(16,16,11),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(32,2,34),(32,4,36),(32,8,40),(32,16,11),(32,16,12),(32,16,13),(32,16,14),(32,16,15),(32,16,17),(32,16,18),(32,16,19),(32,16,20),(32,16,21),(32,16,22),(32,16,23),(32,16,24),(32,16,25),(32,16,26),(32,16,27),(32,16,28),(32,16,29),(32,16,30),(32,16,31),(32,16,33),(32,16,34),(32,16,35),(32,16,36),(32,16,37),(32,16,38),(32,16,39),(32,16,40),(32,16,41),(32,16,42),(32,16,43),(32,16,44),(32,16,45),(32,16,46),(32,16,47),(32,32,64),(48,1,49),(48,2,50),(48,4,52),(48,8,56),(48,16,64),(48,32,80),(48,48,96)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3447
  · exact T7_3448
  · exact T7_3449
  · exact T7_3450
  · exact T7_3451
  · exact T7_3452
  · exact T7_3453
  · exact T7_3454
  · exact T7_3455
  · exact T7_3456
  · exact T7_3457
  · exact T7_3458
  · exact T7_3459
  · exact T7_3460
  · exact T7_3461
  · exact T7_3462
  · exact T7_3463
  · exact T7_3464
  · exact T7_3465
  · exact T7_3466
  · exact T7_3467
  · exact T7_3468
  · exact T7_3469
  · exact T7_3470
  · exact T7_3471
  · exact T7_3472
  · exact T7_3473
  · exact T7_3474
  · exact T7_3475
  · exact T7_3476
  · exact T7_3477
  · exact T7_3478
  · exact T7_3479
  · exact T7_3480
  · exact T7_3481
  · exact T7_3482
  · exact T7_3483
  · exact T7_3484
  · exact T7_3485
  · exact T7_3486
  · exact T7_3487
  · exact T7_3488
  · exact T7_3489
  · exact T7_3490
  · exact T7_3491
  · exact T7_3492
  · exact T7_3493
  · exact T7_3494
  · exact T7_3495
  · exact T7_3496
  · exact T7_3497
  · exact T7_3498
  · exact T7_3499
  · exact T7_3500
  · exact T7_3501
  · exact T7_3502
  · exact T7_3503
  · exact T7_3504
  · exact T7_3505
  · exact T7_3506
  · exact T7_3507
  · exact T7_3508
  · exact T7_3509
  · exact T7_3510
  · exact T7_3511
  · exact T7_3512
  · exact T7_3513
  · exact T7_3514
  · exact T7_3515
  · exact T7_3516
  · exact T7_3517
  · exact T7_3518
  · exact T7_3519
private theorem T6_761 : sieve roster 2 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32,64}) (ds:=[0,1,2,4,8,16,32,64]) (mx:=64) (k:=28) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,12),(8,8,10),(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(16,2,18),(16,4,20),(16,8,24),(16,16,10),(16,16,11),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(32,1,33),(32,2,34),(32,4,36),(32,8,40),(32,16,48),(32,32,10),(32,32,11),(32,32,12),(32,32,13),(32,32,14),(32,32,15),(32,32,17),(32,32,18),(32,32,19),(32,32,20),(32,32,21),(32,32,22),(32,32,23),(32,32,24),(32,32,25),(32,32,26),(32,32,27),(32,32,28),(32,32,29),(32,32,30),(32,32,31),(32,32,33),(32,32,34),(32,32,36),(32,32,40),(32,32,48),(64,1,65),(64,2,66),(64,4,68),(64,8,72),(64,16,80),(64,32,96),(64,64,128)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_3520
  · exact T7_3521
  · exact T7_3522
  · exact T7_3523
  · exact T7_3524
  · exact T7_3525
  · exact T7_3526
  · exact T7_3527
  · exact T7_3528
  · exact T7_3529
  · exact T7_3530
  · exact T7_3531
  · exact T7_3532
  · exact T7_3533
  · exact T7_3534
  · exact T7_3535
  · exact T7_3536
  · exact T7_3537
  · exact T7_3538
  · exact T7_3539
  · exact T7_3540
  · exact T7_3541
  · exact T7_3542
  · exact T7_3543
  · exact T7_3544
  · exact T7_3545
  · exact T7_3546
  · exact T7_3547
  · exact T7_3548
  · exact T7_3549
  · exact T7_3550
  · exact T7_3551
  · exact T7_3552
  · exact T7_3553
  · exact T7_3554
  · exact T7_3555
  · exact T7_3556
  · exact T7_3557
  · exact T7_3558
  · exact T7_3559
  · exact T7_3560
  · exact T7_3561
  · exact T7_3562
  · exact T7_3563
  · exact T7_3564
  · exact T7_3565
  · exact T7_3566
  · exact T7_3567
  · exact T7_3568
  · exact T7_3569
  · exact T7_3570
  · exact T7_3571
  · exact T7_3572
  · exact T7_3573
  · exact T7_3574
  · exact T7_3575
  · exact T7_3576
  · exact T7_3577
  · exact T7_3578
  · exact T7_3579
  · exact T7_3580
  · exact T7_3581
  · exact T7_3582
  · exact T7_3583
  · exact T7_3584
  · exact T7_3585
  · exact T7_3586
  · exact T7_3587
  · exact T7_3588
private theorem T5_150 : sieve roster 3 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,32}) (ds:=[0,1,2,4,8,16,32]) (mx:=32) (k:=18) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,4,7),(8,1,9),(8,2,10),(8,4,12),(8,8,7),(8,8,9),(8,8,10),(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(16,1,17),(16,2,18),(16,4,20),(16,8,24),(16,16,7),(16,16,9),(16,16,10),(16,16,11),(16,16,12),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,20),(16,16,24),(32,1,33),(32,2,34),(32,4,36),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_728
  · exact T6_729
  · exact T6_730
  · exact T6_731
  · exact T6_732
  · exact T6_733
  · exact T6_734
  · exact T6_735
  · exact T6_736
  · exact T6_737
  · exact T6_738
  · exact T6_739
  · exact T6_740
  · exact T6_741
  · exact T6_742
  · exact T6_743
  · exact T6_744
  · exact T6_745
  · exact T6_746
  · exact T6_747
  · exact T6_748
  · exact T6_749
  · exact T6_750
  · exact T6_751
  · exact T6_752
  · exact T6_753
  · exact T6_754
  · exact T6_755
  · exact T6_756
  · exact T6_757
  · exact T6_758
  · exact T6_759
  · exact T6_760
  · exact T6_761
theorem row5_150 : sieve roster 3 [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_150
#print axioms row5_150
end MF25.ChapterSix.Table56
end
