module
public import Hist56.Guided150
public import Hist56.GuidedBundle037_0
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow037.lean
section
namespace MF25.ChapterSix.Table56
namespace GP149
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 17 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16,24} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8,16,24} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F0
theorem T6_695 : sieve roster 2 [(8,2,10),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem B0 : gpK [(8,8,11),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 11 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_699 : sieve roster 2 [(8,8,11),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem B1 : gpK [(8,8,13),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 13 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_701 : sieve roster 2 [(8,8,13),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B1
theorem B2 : gpK [(8,8,14),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 14 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_702 : sieve roster 2 [(8,8,14),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B2
theorem B3 : gpK [(8,8,15),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 15 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_703 : sieve roster 2 [(8,8,15),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B3
theorem F1 : fee56 {0,1,2,4,8,16,24} 16 1 17 ≤ 3 := (cost_cut {0,1,2,4,8,16,24} 16 1 17 2 (by decide +kernel)).trans (by decide +kernel)
theorem C2 : cash [(16,1,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F1
theorem T6_704 : sieve roster 2 [(16,1,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,16,24} 16 8 9 ≤ 2 := (cost_forced {0,1,2,4,8,16,24} 16 8 9).trans (by decide +kernel)
theorem C3 : cash [(16,8,9),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F2
theorem T6_707 : sieve roster 2 [(16,8,9),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,16,24} 16 8 10 ≤ 3 := (cost_forced {0,1,2,4,8,16,24} 16 8 10).trans (by decide +kernel)
theorem C4 : cash [(16,8,10),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F3
theorem T6_708 : sieve roster 2 [(16,8,10),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,16,24} 16 8 11 ≤ 3 := (cost_forced {0,1,2,4,8,16,24} 16 8 11).trans (by decide +kernel)
theorem C5 : cash [(16,8,11),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F4
theorem T6_709 : sieve roster 2 [(16,8,11),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem B4 : gpK [(16,8,13),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 8 13 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_711 : sieve roster 2 [(16,8,13),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B4
theorem B5 : gpK [(16,8,14),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 8 14 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_712 : sieve roster 2 [(16,8,14),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B5
theorem B6 : gpK [(16,8,15),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 8 15 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_713 : sieve roster 2 [(16,8,15),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B6
theorem B7 : gpK [(16,8,19),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 8 19 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_716 : sieve roster 2 [(16,8,19),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B7
theorem B8 : gpK [(16,8,21),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 8 21 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_718 : sieve roster 2 [(16,8,21),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B8
theorem B9 : gpK [(16,8,22),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 8 22 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_719 : sieve roster 2 [(16,8,22),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B9
theorem B10 : gpK [(16,8,23),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 8 23 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_720 : sieve roster 2 [(16,8,23),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B10
theorem F5 : fee56 {0,1,2,4,8,16,24} 16 2 18 ≤ 4 := (cost_cut {0,1,2,4,8,16,24} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C6 : cash [(16,2,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F5
theorem F6 : fee56 {0,1,2,4,8,16,18,24} 24 18 42 ≤ 11 := (cost_basic {0,1,2,4,8,16,18,24} 24 18 42).trans (by decide +kernel)
theorem C7 : cash [(24,18,42),(16,2,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,24}) (by decide +kernel) C6 F6
theorem T7_2649 : sieve roster 1 [(24,18,42),(16,2,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,16,24} 16 8 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,24} 16 8 12).trans (by decide +kernel)
theorem C8 : cash [(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F7
theorem F8 : fee56 {0,1,2,4,8,12,16,24} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,24} 16 12 28).trans (by decide +kernel)
theorem C9 : cash [(16,12,28),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C8 F8
theorem T7_2662 : sieve roster 1 [(16,12,28),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,24} 16 16 32).trans (by decide +kernel)
theorem C10 : cash [(16,16,32),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C8 F9
theorem T7_2663 : sieve roster 1 [(16,16,32),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,16,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,24} 24 8 32).trans (by decide +kernel)
theorem C11 : cash [(24,8,32),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C8 F10
theorem T7_2664 : sieve roster 1 [(24,8,32),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,12,16,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,24} 24 12 36).trans (by decide +kernel)
theorem C12 : cash [(24,12,36),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C8 F11
theorem T7_2665 : sieve roster 1 [(24,12,36),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,24} 24 16 40).trans (by decide +kernel)
theorem C13 : cash [(24,16,40),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C8 F12
theorem T7_2666 : sieve roster 1 [(24,16,40),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,16,24} 16 8 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,24} 16 8 17).trans (by decide +kernel)
theorem C14 : cash [(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F13
theorem F14 : fee56 {0,1,2,4,8,16,17,24} 17 16 33 ≤ 9 := (cost_basic {0,1,2,4,8,16,17,24} 17 16 33).trans (by decide +kernel)
theorem C15 : cash [(17,16,33),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,24}) (by decide +kernel) C14 F14
theorem T7_2686 : sieve roster 1 [(17,16,33),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,16,17,24} 17 17 34 ≤ 10 := (cost_basic {0,1,2,4,8,16,17,24} 17 17 34).trans (by decide +kernel)
theorem C16 : cash [(17,17,34),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,24}) (by decide +kernel) C14 F15
theorem T7_2687 : sieve roster 1 [(17,17,34),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,16,17,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,16,17,24} 24 8 32).trans (by decide +kernel)
theorem C17 : cash [(24,8,32),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,24}) (by decide +kernel) C14 F16
theorem T7_2688 : sieve roster 1 [(24,8,32),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,16,17,24} 24 16 40 ≤ 10 := (cost_basic {0,1,2,4,8,16,17,24} 24 16 40).trans (by decide +kernel)
theorem C18 : cash [(24,16,40),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,24}) (by decide +kernel) C14 F17
theorem T7_2689 : sieve roster 1 [(24,16,40),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,16,24} 16 8 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,24} 16 8 18).trans (by decide +kernel)
theorem C19 : cash [(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F18
theorem F19 : fee56 {0,1,2,4,8,16,18,24} 18 16 34 ≤ 9 := (cost_basic {0,1,2,4,8,16,18,24} 18 16 34).trans (by decide +kernel)
theorem C20 : cash [(18,16,34),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,24}) (by decide +kernel) C19 F19
theorem T7_2692 : sieve roster 1 [(18,16,34),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,16,18,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,16,18,24} 24 8 32).trans (by decide +kernel)
theorem C21 : cash [(24,8,32),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,24}) (by decide +kernel) C19 F20
theorem T7_2694 : sieve roster 1 [(24,8,32),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem C22 : cash [(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F21 : fee56 {0,1,2,4,8,16,24,32} 16 16 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 13).trans (by decide +kernel)
theorem C23 : cash [(16,16,13),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F21
theorem T7_2728 : sieve roster 1 [(16,16,13),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,16,24,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 14).trans (by decide +kernel)
theorem C24 : cash [(16,16,14),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F22
theorem T7_2729 : sieve roster 1 [(16,16,14),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,16,24,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 15).trans (by decide +kernel)
theorem C25 : cash [(16,16,15),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F23
theorem T7_2730 : sieve roster 1 [(16,16,15),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,16,24,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 17).trans (by decide +kernel)
theorem C26 : cash [(16,16,17),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F24
theorem T7_2731 : sieve roster 1 [(16,16,17),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,16,24,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 18).trans (by decide +kernel)
theorem C27 : cash [(16,16,18),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F25
theorem T7_2732 : sieve roster 1 [(16,16,18),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,16,24,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 16 16 19).trans (by decide +kernel)
theorem C28 : cash [(16,16,19),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F26
theorem T7_2733 : sieve roster 1 [(16,16,19),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,16,24,32} 24 8 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 13).trans (by decide +kernel)
theorem C29 : cash [(24,8,13),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F27
theorem T7_2745 : sieve roster 1 [(24,8,13),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,16,24,32} 24 8 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 14).trans (by decide +kernel)
theorem C30 : cash [(24,8,14),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F28
theorem T7_2746 : sieve roster 1 [(24,8,14),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,16,24,32} 24 8 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 15).trans (by decide +kernel)
theorem C31 : cash [(24,8,15),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F29
theorem T7_2747 : sieve roster 1 [(24,8,15),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,16,24,32} 24 8 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 17).trans (by decide +kernel)
theorem C32 : cash [(24,8,17),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F30
theorem T7_2748 : sieve roster 1 [(24,8,17),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,8,16,24,32} 24 8 18 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 18).trans (by decide +kernel)
theorem C33 : cash [(24,8,18),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F31
theorem T7_2749 : sieve roster 1 [(24,8,18),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,16,24,32} 24 8 19 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 19).trans (by decide +kernel)
theorem C34 : cash [(24,8,19),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F32
theorem T7_2750 : sieve roster 1 [(24,8,19),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,16,24,32} 24 8 20 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 20).trans (by decide +kernel)
theorem C35 : cash [(24,8,20),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F33
theorem T7_2751 : sieve roster 1 [(24,8,20),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,16,24,32} 24 8 21 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 21).trans (by decide +kernel)
theorem C36 : cash [(24,8,21),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F34
theorem T7_2752 : sieve roster 1 [(24,8,21),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,16,24,32} 24 8 22 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 22).trans (by decide +kernel)
theorem C37 : cash [(24,8,22),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F35
theorem T7_2753 : sieve roster 1 [(24,8,22),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,8,16,24,32} 24 8 23 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 23).trans (by decide +kernel)
theorem C38 : cash [(24,8,23),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F36
theorem T7_2754 : sieve roster 1 [(24,8,23),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,16,24,32} 24 8 25 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 25).trans (by decide +kernel)
theorem C39 : cash [(24,8,25),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F37
theorem T7_2755 : sieve roster 1 [(24,8,25),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,8,16,24,32} 24 8 26 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 26).trans (by decide +kernel)
theorem C40 : cash [(24,8,26),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F38
theorem T7_2756 : sieve roster 1 [(24,8,26),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,8,16,24,32} 24 8 27 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,32} 24 8 27).trans (by decide +kernel)
theorem C41 : cash [(24,8,27),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C22 F39
theorem T7_2757 : sieve roster 1 [(24,8,27),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,8,16,24} 24 1 25 ≤ 4 := (cost_cut {0,1,2,4,8,16,24} 24 1 25 2 (by decide +kernel)).trans (by decide +kernel)
theorem C42 : cash [(24,1,25),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F40
theorem F41 : fee56 {0,1,2,4,8,16,24,25} 25 24 49 ≤ 11 := (cost_basic {0,1,2,4,8,16,24,25} 25 24 49).trans (by decide +kernel)
theorem C43 : cash [(25,24,49),(24,1,25),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,25}) (by decide +kernel) C42 F41
theorem T7_2769 : sieve roster 1 [(25,24,49),(24,1,25),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,4,8,16,24} 24 2 26 ≤ 5 := (cost_cut {0,1,2,4,8,16,24} 24 2 26 4 (by decide +kernel)).trans (by decide +kernel)
theorem C44 : cash [(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,24}) (by decide +kernel) C0 F42
theorem F43 : fee56 {0,1,2,4,8,16,24,26} 24 24 48 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,26} 24 24 48).trans (by decide +kernel)
theorem C45 : cash [(24,24,48),(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,26}) (by decide +kernel) C44 F43
theorem T7_2771 : sieve roster 1 [(24,24,48),(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F44 : fee56 {0,1,2,4,8,16,24,26} 26 16 42 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,26} 26 16 42).trans (by decide +kernel)
theorem C46 : cash [(26,16,42),(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,26}) (by decide +kernel) C44 F44
theorem T7_2772 : sieve roster 1 [(26,16,42),(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem C47 : cash [(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem C48 : cash [(16,16,13),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F21
theorem T7_2781 : sieve roster 1 [(16,16,13),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem C49 : cash [(16,16,14),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F22
theorem T7_2782 : sieve roster 1 [(16,16,14),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem C50 : cash [(16,16,15),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F23
theorem T7_2783 : sieve roster 1 [(16,16,15),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem C51 : cash [(16,16,17),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F24
theorem T7_2784 : sieve roster 1 [(16,16,17),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem C52 : cash [(16,16,18),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F25
theorem T7_2785 : sieve roster 1 [(16,16,18),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem C53 : cash [(16,16,19),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F26
theorem T7_2786 : sieve roster 1 [(16,16,19),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem C54 : cash [(24,8,13),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F27
theorem T7_2798 : sieve roster 1 [(24,8,13),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem C55 : cash [(24,8,14),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F28
theorem T7_2799 : sieve roster 1 [(24,8,14),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem C56 : cash [(24,8,15),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F29
theorem T7_2800 : sieve roster 1 [(24,8,15),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem C57 : cash [(24,8,17),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F30
theorem T7_2801 : sieve roster 1 [(24,8,17),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem C58 : cash [(24,8,18),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F31
theorem T7_2802 : sieve roster 1 [(24,8,18),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem C59 : cash [(24,8,19),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F32
theorem T7_2803 : sieve roster 1 [(24,8,19),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem C60 : cash [(24,8,20),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F33
theorem T7_2804 : sieve roster 1 [(24,8,20),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem C61 : cash [(24,8,21),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F34
theorem T7_2805 : sieve roster 1 [(24,8,21),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C61 _) _) (by decide +kernel))
theorem C62 : cash [(24,8,22),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F35
theorem T7_2806 : sieve roster 1 [(24,8,22),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C62 _) _) (by decide +kernel))
theorem C63 : cash [(24,8,23),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F36
theorem T7_2807 : sieve roster 1 [(24,8,23),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C63 _) _) (by decide +kernel))
theorem C64 : cash [(24,8,25),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F37
theorem T7_2808 : sieve roster 1 [(24,8,25),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C64 _) _) (by decide +kernel))
theorem C65 : cash [(24,8,26),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F38
theorem T7_2809 : sieve roster 1 [(24,8,26),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C65 _) _) (by decide +kernel))
theorem C66 : cash [(24,8,27),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,32}) (by decide +kernel) C47 F39
theorem T7_2810 : sieve roster 1 [(24,8,27),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C66 _) _) (by decide +kernel))
theorem C67 : cash [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F45 : fee56 {0,1,2,4,8,16,24,40} 16 8 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,40} 16 8 12).trans (by decide +kernel)
theorem C68 : cash [(16,8,12),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F45
theorem T7_2822 : sieve roster 1 [(16,8,12),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C68 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,8,16,24,40} 16 8 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,40} 16 8 13).trans (by decide +kernel)
theorem C69 : cash [(16,8,13),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F46
theorem T7_2823 : sieve roster 1 [(16,8,13),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C69 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,8,16,24,40} 16 8 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,40} 16 8 14).trans (by decide +kernel)
theorem C70 : cash [(16,8,14),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F47
theorem T7_2824 : sieve roster 1 [(16,8,14),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C70 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,8,16,24,40} 16 8 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,40} 16 8 15).trans (by decide +kernel)
theorem C71 : cash [(16,8,15),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F48
theorem T7_2825 : sieve roster 1 [(16,8,15),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C71 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,8,16,24,40} 16 8 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,40} 16 8 17).trans (by decide +kernel)
theorem C72 : cash [(16,8,17),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F49
theorem T7_2826 : sieve roster 1 [(16,8,17),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C72 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,8,16,24,40} 16 8 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,40} 16 8 18).trans (by decide +kernel)
theorem C73 : cash [(16,8,18),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F50
theorem T7_2827 : sieve roster 1 [(16,8,18),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C73 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,8,16,24,40} 16 8 19 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,40} 16 8 19).trans (by decide +kernel)
theorem C74 : cash [(16,8,19),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F51
theorem T7_2828 : sieve roster 1 [(16,8,19),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C74 _) _) (by decide +kernel))
theorem F52 : fee56 {0,1,2,4,8,16,24,40} 24 16 12 ≤ 2 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 12).trans (by decide +kernel)
theorem C75 : cash [(24,16,12),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F52
theorem T7_2836 : sieve roster 1 [(24,16,12),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C75 _) _) (by decide +kernel))
theorem F53 : fee56 {0,1,2,4,8,16,24,40} 24 16 13 ≤ 2 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 13).trans (by decide +kernel)
theorem C76 : cash [(24,16,13),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F53
theorem T7_2837 : sieve roster 1 [(24,16,13),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C76 _) _) (by decide +kernel))
theorem F54 : fee56 {0,1,2,4,8,16,24,40} 24 16 14 ≤ 2 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 14).trans (by decide +kernel)
theorem C77 : cash [(24,16,14),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F54
theorem T7_2838 : sieve roster 1 [(24,16,14),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C77 _) _) (by decide +kernel))
theorem F55 : fee56 {0,1,2,4,8,16,24,40} 24 16 15 ≤ 2 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 15).trans (by decide +kernel)
theorem C78 : cash [(24,16,15),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F55
theorem T7_2839 : sieve roster 1 [(24,16,15),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C78 _) _) (by decide +kernel))
theorem F56 : fee56 {0,1,2,4,8,16,24,40} 24 16 17 ≤ 3 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 17).trans (by decide +kernel)
theorem C79 : cash [(24,16,17),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F56
theorem T7_2840 : sieve roster 1 [(24,16,17),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C79 _) _) (by decide +kernel))
theorem F57 : fee56 {0,1,2,4,8,16,24,40} 24 16 18 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 18).trans (by decide +kernel)
theorem C80 : cash [(24,16,18),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F57
theorem T7_2841 : sieve roster 1 [(24,16,18),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C80 _) _) (by decide +kernel))
theorem F58 : fee56 {0,1,2,4,8,16,24,40} 24 16 19 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 19).trans (by decide +kernel)
theorem C81 : cash [(24,16,19),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F58
theorem T7_2842 : sieve roster 1 [(24,16,19),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C81 _) _) (by decide +kernel))
theorem F59 : fee56 {0,1,2,4,8,16,24,40} 24 16 20 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 20).trans (by decide +kernel)
theorem C82 : cash [(24,16,20),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F59
theorem T7_2843 : sieve roster 1 [(24,16,20),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C82 _) _) (by decide +kernel))
theorem F60 : fee56 {0,1,2,4,8,16,24,40} 24 16 21 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 21).trans (by decide +kernel)
theorem C83 : cash [(24,16,21),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F60
theorem T7_2844 : sieve roster 1 [(24,16,21),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C83 _) _) (by decide +kernel))
theorem F61 : fee56 {0,1,2,4,8,16,24,40} 24 16 22 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 22).trans (by decide +kernel)
theorem C84 : cash [(24,16,22),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F61
theorem T7_2845 : sieve roster 1 [(24,16,22),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C84 _) _) (by decide +kernel))
theorem F62 : fee56 {0,1,2,4,8,16,24,40} 24 16 23 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 23).trans (by decide +kernel)
theorem C85 : cash [(24,16,23),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F62
theorem T7_2846 : sieve roster 1 [(24,16,23),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C85 _) _) (by decide +kernel))
theorem F63 : fee56 {0,1,2,4,8,16,24,40} 24 16 25 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 25).trans (by decide +kernel)
theorem C86 : cash [(24,16,25),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F63
theorem T7_2847 : sieve roster 1 [(24,16,25),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C86 _) _) (by decide +kernel))
theorem B11 : gpK [(24,16,33),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 16 33 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2855 : sieve roster 1 [(24,16,33),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B11
theorem B12 : gpK [(24,16,34),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 16 34 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2856 : sieve roster 1 [(24,16,34),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B12
theorem B13 : gpK [(24,16,35),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 16 35 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2857 : sieve roster 1 [(24,16,35),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B13
theorem B14 : gpK [(24,16,36),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 16 36 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2858 : sieve roster 1 [(24,16,36),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B14
theorem B15 : gpK [(24,16,37),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 16 37 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2859 : sieve roster 1 [(24,16,37),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B15
theorem B16 : gpK [(24,16,38),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 16 38 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2860 : sieve roster 1 [(24,16,38),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B16
theorem B17 : gpK [(24,16,39),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 24 16 39 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2861 : sieve roster 1 [(24,16,39),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B17
theorem F64 : fee56 {0,1,2,4,8,16,24,40} 40 2 42 ≤ 6 := (cost_cut {0,1,2,4,8,16,24,40} 40 2 42 4 (by decide +kernel)).trans (by decide +kernel)
theorem C87 : cash [(40,2,42),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F64
theorem T7_2863 : sieve roster 1 [(40,2,42),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C87 _) _) (by decide +kernel))
theorem C88 : cash [(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 27 := (tab_basic _).trans (by decide +kernel)
theorem F65 : fee56 {0,1,2,4,8,16,24,48} 8 8 11 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 8 8 11).trans (by decide +kernel)
theorem C89 : cash [(8,8,11),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F65
theorem T7_2869 : sieve roster 1 [(8,8,11),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C89 _) _) (by decide +kernel))
theorem F66 : fee56 {0,1,2,4,8,16,24,48} 16 8 11 ≤ 3 := (cost_forced {0,1,2,4,8,16,24,48} 16 8 11).trans (by decide +kernel)
theorem C90 : cash [(16,8,11),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F66
theorem T7_2875 : sieve roster 1 [(16,8,11),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C90 _) _) (by decide +kernel))
theorem F67 : fee56 {0,1,2,4,8,16,24,48} 16 8 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,48} 16 8 12).trans (by decide +kernel)
theorem C91 : cash [(16,8,12),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F67
theorem T7_2876 : sieve roster 1 [(16,8,12),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C91 _) _) (by decide +kernel))
theorem F68 : fee56 {0,1,2,4,8,16,24,48} 16 8 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,48} 16 8 13).trans (by decide +kernel)
theorem C92 : cash [(16,8,13),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F68
theorem T7_2877 : sieve roster 1 [(16,8,13),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C92 _) _) (by decide +kernel))
theorem F69 : fee56 {0,1,2,4,8,16,24,48} 16 8 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,48} 16 8 14).trans (by decide +kernel)
theorem C93 : cash [(16,8,14),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F69
end GP149
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP149
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2878 : sieve roster 1 [(16,8,14),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C93 _) _) (by decide +kernel))
theorem F70 : fee56 {0,1,2,4,8,16,24,48} 16 8 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,24,48} 16 8 15).trans (by decide +kernel)
theorem C94 : cash [(16,8,15),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F70
theorem T7_2879 : sieve roster 1 [(16,8,15),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C94 _) _) (by decide +kernel))
theorem F71 : fee56 {0,1,2,4,8,16,24,48} 16 8 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 16 8 17).trans (by decide +kernel)
theorem C95 : cash [(16,8,17),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F71
theorem T7_2880 : sieve roster 1 [(16,8,17),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C95 _) _) (by decide +kernel))
theorem F72 : fee56 {0,1,2,4,8,16,24,48} 24 2 26 ≤ 5 := (cost_cut {0,1,2,4,8,16,24,48} 24 2 26 4 (by decide +kernel)).trans (by decide +kernel)
theorem C96 : cash [(24,2,26),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F72
theorem T7_2888 : sieve roster 1 [(24,2,26),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C96 _) _) (by decide +kernel))
theorem F73 : fee56 {0,1,2,4,8,16,24,48} 24 24 11 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 11).trans (by decide +kernel)
theorem C97 : cash [(24,24,11),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F73
theorem T7_2892 : sieve roster 1 [(24,24,11),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C97 _) _) (by decide +kernel))
theorem F74 : fee56 {0,1,2,4,8,16,24,48} 24 24 12 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 12).trans (by decide +kernel)
theorem C98 : cash [(24,24,12),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F74
theorem T7_2893 : sieve roster 1 [(24,24,12),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C98 _) _) (by decide +kernel))
theorem F75 : fee56 {0,1,2,4,8,16,24,48} 24 24 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 13).trans (by decide +kernel)
theorem C99 : cash [(24,24,13),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F75
theorem T7_2894 : sieve roster 1 [(24,24,13),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C99 _) _) (by decide +kernel))
theorem F76 : fee56 {0,1,2,4,8,16,24,48} 24 24 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 14).trans (by decide +kernel)
theorem C100 : cash [(24,24,14),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F76
theorem T7_2895 : sieve roster 1 [(24,24,14),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C100 _) _) (by decide +kernel))
theorem F77 : fee56 {0,1,2,4,8,16,24,48} 24 24 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 15).trans (by decide +kernel)
theorem C101 : cash [(24,24,15),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F77
theorem T7_2896 : sieve roster 1 [(24,24,15),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C101 _) _) (by decide +kernel))
theorem F78 : fee56 {0,1,2,4,8,16,24,48} 24 24 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 17).trans (by decide +kernel)
theorem C102 : cash [(24,24,17),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F78
theorem T7_2897 : sieve roster 1 [(24,24,17),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C102 _) _) (by decide +kernel))
theorem F79 : fee56 {0,1,2,4,8,16,24,48} 24 24 18 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 18).trans (by decide +kernel)
theorem C103 : cash [(24,24,18),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F79
theorem T7_2898 : sieve roster 1 [(24,24,18),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C103 _) _) (by decide +kernel))
theorem F80 : fee56 {0,1,2,4,8,16,24,48} 24 24 19 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 19).trans (by decide +kernel)
theorem C104 : cash [(24,24,19),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F80
theorem T7_2899 : sieve roster 1 [(24,24,19),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C104 _) _) (by decide +kernel))
theorem F81 : fee56 {0,1,2,4,8,16,24,48} 24 24 20 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 20).trans (by decide +kernel)
theorem C105 : cash [(24,24,20),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F81
theorem T7_2900 : sieve roster 1 [(24,24,20),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C105 _) _) (by decide +kernel))
theorem F82 : fee56 {0,1,2,4,8,16,24,48} 24 24 21 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 21).trans (by decide +kernel)
theorem C106 : cash [(24,24,21),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F82
theorem T7_2901 : sieve roster 1 [(24,24,21),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C106 _) _) (by decide +kernel))
theorem F83 : fee56 {0,1,2,4,8,16,24,48} 24 24 22 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 22).trans (by decide +kernel)
theorem C107 : cash [(24,24,22),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F83
theorem T7_2902 : sieve roster 1 [(24,24,22),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C107 _) _) (by decide +kernel))
theorem F84 : fee56 {0,1,2,4,8,16,24,48} 24 24 23 ≤ 5 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 23).trans (by decide +kernel)
theorem C108 : cash [(24,24,23),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F84
theorem T7_2903 : sieve roster 1 [(24,24,23),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C108 _) _) (by decide +kernel))
theorem F85 : fee56 {0,1,2,4,8,16,24,48} 48 1 49 ≤ 5 := (cost_cut {0,1,2,4,8,16,24,48} 48 1 49 2 (by decide +kernel)).trans (by decide +kernel)
theorem C109 : cash [(48,1,49),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F85
theorem T7_2913 : sieve roster 1 [(48,1,49),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C109 _) _) (by decide +kernel))
theorem L8_879 : sieve roster 0 [(32,24,17),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_880 : sieve roster 0 [(32,24,18),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_881 : sieve roster 0 [(32,24,19),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_882 : sieve roster 0 [(32,24,20),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_883 : sieve roster 0 [(32,24,21),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_884 : sieve roster 0 [(32,24,22),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_885 : sieve roster 0 [(32,24,23),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_886 : sieve roster 0 [(32,24,25),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_887 : sieve roster 0 [(32,24,26),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_888 : sieve roster 0 [(32,24,27),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_889 : sieve roster 0 [(32,24,28),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_890 : sieve roster 0 [(32,24,29),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_891 : sieve roster 0 [(32,24,30),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_892 : sieve roster 0 [(32,24,31),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_893 : sieve roster 0 [(32,24,33),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_894 : sieve roster 0 [(32,24,34),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_895 : sieve roster 0 [(32,24,35),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_896 : sieve roster 0 [(32,24,36),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_897 : sieve roster 0 [(32,24,37),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_898 : sieve roster 0 [(32,24,38),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_899 : sieve roster 0 [(32,24,39),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_900 : sieve roster 0 [(32,24,40),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_901 : sieve roster 0 [(32,24,41),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_902 : sieve roster 0 [(32,24,42),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_903 : sieve roster 0 [(32,24,43),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_904 : sieve roster 0 [(32,24,44),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_905 : sieve roster 0 [(32,24,45),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_906 : sieve roster 0 [(32,24,46),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_907 : sieve roster 0 [(32,24,47),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_908 : sieve roster 0 [(32,24,48),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_909 : sieve roster 0 [(32,24,49),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_910 : sieve roster 0 [(32,24,50),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_911 : sieve roster 0 [(32,24,51),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_912 : sieve roster 0 [(32,24,52),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_913 : sieve roster 0 [(32,24,53),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_914 : sieve roster 0 [(32,24,54),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_915 : sieve roster 0 [(32,24,55),(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_916 : sieve roster 0 [(32,24,56),(32,32,64),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_917 : sieve roster 0 [(32,32,56),(32,32,64),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem C110 : cash [(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem L8_918 : sieve roster 0 [(28,28,56),(28,24,52),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_919 : sieve roster 0 [(28,24,52),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_920 : sieve roster 0 [(28,28,17),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_921 : sieve roster 0 [(28,28,18),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_922 : sieve roster 0 [(28,28,19),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_923 : sieve roster 0 [(28,28,20),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_924 : sieve roster 0 [(28,28,21),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_925 : sieve roster 0 [(28,28,22),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_926 : sieve roster 0 [(28,28,23),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_927 : sieve roster 0 [(28,28,25),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_928 : sieve roster 0 [(28,28,26),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_929 : sieve roster 0 [(28,28,27),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_930 : sieve roster 0 [(28,28,29),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_931 : sieve roster 0 [(28,28,30),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_932 : sieve roster 0 [(28,28,31),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_933 : sieve roster 0 [(28,28,32),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_934 : sieve roster 0 [(28,28,33),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_935 : sieve roster 0 [(28,28,34),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_936 : sieve roster 0 [(28,28,35),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_937 : sieve roster 0 [(28,28,36),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_938 : sieve roster 0 [(28,28,37),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_939 : sieve roster 0 [(28,28,38),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_940 : sieve roster 0 [(28,28,39),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_941 : sieve roster 0 [(28,28,40),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_942 : sieve roster 0 [(28,28,41),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_943 : sieve roster 0 [(28,28,42),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_944 : sieve roster 0 [(28,28,43),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_945 : sieve roster 0 [(28,28,44),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_946 : sieve roster 0 [(28,28,45),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_947 : sieve roster 0 [(28,28,46),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_948 : sieve roster 0 [(28,28,47),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_949 : sieve roster 0 [(28,28,48),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_950 : sieve roster 0 [(28,28,52),(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_951 : sieve roster 0 [(32,24,17),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_952 : sieve roster 0 [(32,24,18),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_953 : sieve roster 0 [(32,24,19),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_954 : sieve roster 0 [(32,24,20),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_955 : sieve roster 0 [(32,24,21),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_956 : sieve roster 0 [(32,24,22),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_957 : sieve roster 0 [(32,24,23),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_958 : sieve roster 0 [(32,24,25),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_959 : sieve roster 0 [(32,24,26),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_960 : sieve roster 0 [(32,24,27),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_961 : sieve roster 0 [(32,24,28),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_962 : sieve roster 0 [(32,24,29),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_963 : sieve roster 0 [(32,24,30),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_964 : sieve roster 0 [(32,24,31),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_965 : sieve roster 0 [(32,24,33),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_966 : sieve roster 0 [(32,24,34),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_967 : sieve roster 0 [(32,24,35),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_968 : sieve roster 0 [(32,24,36),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_969 : sieve roster 0 [(32,24,37),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_970 : sieve roster 0 [(32,24,38),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_971 : sieve roster 0 [(32,24,39),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_972 : sieve roster 0 [(32,24,40),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_973 : sieve roster 0 [(32,24,41),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_974 : sieve roster 0 [(32,24,42),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_975 : sieve roster 0 [(32,24,43),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_976 : sieve roster 0 [(32,24,44),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_977 : sieve roster 0 [(32,24,45),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_978 : sieve roster 0 [(32,24,46),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_979 : sieve roster 0 [(32,24,47),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_980 : sieve roster 0 [(32,24,48),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_981 : sieve roster 0 [(32,24,49),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_982 : sieve roster 0 [(32,24,50),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_983 : sieve roster 0 [(32,24,51),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_984 : sieve roster 0 [(32,24,52),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_985 : sieve roster 0 [(32,24,53),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_986 : sieve roster 0 [(32,24,54),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_987 : sieve roster 0 [(32,24,55),(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_988 : sieve roster 0 [(32,24,56),(32,32,64),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_989 : sieve roster 0 [(32,32,56),(32,32,64),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F86 : fee56 {0,1,2,4,8,16,24,40} 24 16 28 ≤ 8 := (cost_forced {0,1,2,4,8,16,24,40} 24 16 28).trans (by decide +kernel)
theorem C111 : cash [(24,16,28),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,16,24,40}) (by decide +kernel) C67 F86
theorem F87 : fee56 {0,1,2,4,8,16,24,28,40} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,8,16,24,28,40} 28 28 56).trans (by decide +kernel)
theorem C112 : cash [(28,28,56),(24,16,28),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,24,28,40}) (by decide +kernel) C111 F87
theorem L8_992 : sieve roster 0 [(28,28,56),(24,16,28),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C112 (by decide +kernel)
theorem C113 : cash [(40,16,56),(40,24,64),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_993 : sieve roster 0 [(40,16,56),(40,24,64),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C113 (by decide +kernel)
theorem L8_994 : sieve roster 0 [(40,24,56),(40,24,64),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_995 : sieve roster 0 [(40,16,56),(40,40,80),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_996 : sieve roster 0 [(40,40,56),(40,40,80),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F88 : fee56 {0,1,2,4,8,16,24,48} 24 24 25 ≤ 6 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 25).trans (by decide +kernel)
theorem C114 : cash [(24,24,25),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F88
theorem F89 : fee56 {0,1,2,4,8,16,24,25,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,25,48} 48 8 56).trans (by decide +kernel)
theorem C115 : cash [(48,8,56),(24,24,25),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 43 := tab_cons (D:={0,1,2,4,8,16,24,25,48}) (by decide +kernel) C114 F89
theorem L8_1005 : sieve roster 0 [(48,8,56),(24,24,25),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C115 (by decide +kernel)
theorem F90 : fee56 {0,1,2,4,8,16,24,48} 24 24 26 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 26).trans (by decide +kernel)
theorem C116 : cash [(24,24,26),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F90
theorem F91 : fee56 {0,1,2,4,8,16,24,26,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,26,48} 48 8 56).trans (by decide +kernel)
theorem C117 : cash [(48,8,56),(24,24,26),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 44 := tab_cons (D:={0,1,2,4,8,16,24,26,48}) (by decide +kernel) C116 F91
theorem L8_1006 : sieve roster 0 [(48,8,56),(24,24,26),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C117 (by decide +kernel)
theorem F92 : fee56 {0,1,2,4,8,16,24,48} 24 24 27 ≤ 7 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 27).trans (by decide +kernel)
theorem C118 : cash [(24,24,27),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F92
theorem F93 : fee56 {0,1,2,4,8,16,24,27,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,27,48} 48 8 56).trans (by decide +kernel)
theorem C119 : cash [(48,8,56),(24,24,27),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 44 := tab_cons (D:={0,1,2,4,8,16,24,27,48}) (by decide +kernel) C118 F93
theorem L8_1007 : sieve roster 0 [(48,8,56),(24,24,27),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C119 (by decide +kernel)
theorem L8_1008 : sieve roster 0 [(28,28,56),(24,24,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F94 : fee56 {0,1,2,4,8,16,24,48} 24 24 28 ≤ 8 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 28).trans (by decide +kernel)
theorem C120 : cash [(24,24,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F94
theorem F95 : fee56 {0,1,2,4,8,16,24,28,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,28,48} 48 8 56).trans (by decide +kernel)
theorem C121 : cash [(48,8,56),(24,24,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,24,28,48}) (by decide +kernel) C120 F95
theorem L8_1009 : sieve roster 0 [(48,8,56),(24,24,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C121 (by decide +kernel)
theorem F96 : fee56 {0,1,2,4,8,16,24,48} 24 24 29 ≤ 8 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 29).trans (by decide +kernel)
theorem C122 : cash [(24,24,29),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F96
theorem F97 : fee56 {0,1,2,4,8,16,24,29,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,29,48} 48 8 56).trans (by decide +kernel)
theorem C123 : cash [(48,8,56),(24,24,29),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,24,29,48}) (by decide +kernel) C122 F97
theorem L8_1010 : sieve roster 0 [(48,8,56),(24,24,29),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C123 (by decide +kernel)
theorem F98 : fee56 {0,1,2,4,8,16,24,48} 24 24 30 ≤ 8 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 30).trans (by decide +kernel)
theorem C124 : cash [(24,24,30),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F98
theorem F99 : fee56 {0,1,2,4,8,16,24,30,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,30,48} 48 8 56).trans (by decide +kernel)
theorem C125 : cash [(48,8,56),(24,24,30),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,24,30,48}) (by decide +kernel) C124 F99
theorem L8_1011 : sieve roster 0 [(48,8,56),(24,24,30),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C125 (by decide +kernel)
theorem F100 : fee56 {0,1,2,4,8,16,24,48} 24 24 31 ≤ 8 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 31).trans (by decide +kernel)
theorem C126 : cash [(24,24,31),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F100
theorem F101 : fee56 {0,1,2,4,8,16,24,31,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,31,48} 48 8 56).trans (by decide +kernel)
theorem C127 : cash [(48,8,56),(24,24,31),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,24,31,48}) (by decide +kernel) C126 F101
theorem L8_1012 : sieve roster 0 [(48,8,56),(24,24,31),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C127 (by decide +kernel)
theorem L8_1013 : sieve roster 0 [(32,24,56),(24,24,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F102 : fee56 {0,1,2,4,8,16,24,48} 24 24 32 ≤ 9 := (cost_forced {0,1,2,4,8,16,24,48} 24 24 32).trans (by decide +kernel)
theorem C128 : cash [(24,24,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 36 := tab_cons (D:={0,1,2,4,8,16,24,48}) (by decide +kernel) C88 F102
theorem F103 : fee56 {0,1,2,4,8,16,24,32,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,16,24,32,48} 48 8 56).trans (by decide +kernel)
theorem C129 : cash [(48,8,56),(24,24,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,24,32,48}) (by decide +kernel) C128 F103
theorem L8_1014 : sieve roster 0 [(48,8,56),(24,24,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C129 (by decide +kernel)
theorem L8_1015 : sieve roster 0 [(40,16,56),(24,24,40),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_1016 : sieve roster 0 [(48,8,56),(24,24,40),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem C130 : cash [(48,16,56),(48,16,64),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_1017 : sieve roster 0 [(48,16,56),(48,16,64),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C130 (by decide +kernel)
theorem C131 : cash [(48,8,56),(48,24,72),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_1018 : sieve roster 0 [(48,8,56),(48,24,72),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C131 (by decide +kernel)
theorem L8_1019 : sieve roster 0 [(48,24,56),(48,24,72),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_1020 : sieve roster 0 [(48,8,56),(48,48,96),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_1021 : sieve roster 0 [(48,48,56),(48,48,96),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_2623 : sieve roster 1 [(24,16,40),(8,4,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2624 : sieve roster 1 [(24,24,48),(8,4,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2625 : sieve roster 1 [(24,24,48),(8,8,9),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,24,48}) (ds:=[0,1,2,4,8,9,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2626 : sieve roster 1 [(24,16,40),(8,8,10),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24,40}) (ds:=[0,1,2,4,8,10,16,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2627 : sieve roster 1 [(24,24,48),(8,8,10),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24,48}) (ds:=[0,1,2,4,8,10,16,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2632 : sieve roster 1 [(16,16,32),(8,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2633 : sieve roster 1 [(24,12,36),(8,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2634 : sieve roster 1 [(24,16,40),(8,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2635 : sieve roster 1 [(24,24,48),(8,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2650 : sieve roster 1 [(24,24,48),(16,2,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,48}) (ds:=[0,1,2,4,8,16,18,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2651 : sieve roster 1 [(20,20,40),(16,4,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2652 : sieve roster 1 [(24,16,40),(16,4,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2653 : sieve roster 1 [(24,20,44),(16,4,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,44}) (ds:=[0,1,2,4,8,16,20,24,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2654 : sieve roster 1 [(24,24,48),(16,4,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,48}) (ds:=[0,1,2,4,8,16,20,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2667 : sieve roster 1 [(24,24,48),(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2690 : sieve roster 1 [(24,17,41),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,24,41}) (ds:=[0,1,2,4,8,16,17,24,41]) (mx:=41) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2691 : sieve roster 1 [(24,24,48),(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,24,48}) (ds:=[0,1,2,4,8,16,17,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2693 : sieve roster 1 [(18,18,36),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,36}) (ds:=[0,1,2,4,8,16,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2695 : sieve roster 1 [(24,16,40),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,40}) (ds:=[0,1,2,4,8,16,18,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2696 : sieve roster 1 [(24,18,42),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,42}) (ds:=[0,1,2,4,8,16,18,24,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2697 : sieve roster 1 [(24,24,48),(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,48}) (ds:=[0,1,2,4,8,16,18,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2704 : sieve roster 1 [(20,16,36),(16,8,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,36}) (ds:=[0,1,2,4,8,16,20,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2705 : sieve roster 1 [(20,20,40),(16,8,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2706 : sieve roster 1 [(24,8,32),(16,8,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,32}) (ds:=[0,1,2,4,8,16,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2707 : sieve roster 1 [(24,16,40),(16,8,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2708 : sieve roster 1 [(24,20,44),(16,8,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,44}) (ds:=[0,1,2,4,8,16,20,24,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2709 : sieve roster 1 [(24,24,48),(16,8,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,48}) (ds:=[0,1,2,4,8,16,20,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
end GP149
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP149
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2734 : sieve roster 1 [(16,16,20),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,32}) (ds:=[0,1,2,4,8,16,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2735 : sieve roster 1 [(16,16,21),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,21,24,32}) (ds:=[0,1,2,4,8,16,21,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2736 : sieve roster 1 [(16,16,22),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,22,24,32}) (ds:=[0,1,2,4,8,16,22,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2737 : sieve roster 1 [(16,16,23),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,23,24,32}) (ds:=[0,1,2,4,8,16,23,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2738 : sieve roster 1 [(16,16,25),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,25,32}) (ds:=[0,1,2,4,8,16,24,25,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2739 : sieve roster 1 [(16,16,26),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,32}) (ds:=[0,1,2,4,8,16,24,26,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2740 : sieve roster 1 [(16,16,27),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,27,32}) (ds:=[0,1,2,4,8,16,24,27,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2741 : sieve roster 1 [(16,16,28),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2742 : sieve roster 1 [(16,16,29),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2743 : sieve roster 1 [(16,16,30),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2744 : sieve roster 1 [(16,16,31),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2758 : sieve roster 1 [(24,8,28),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2759 : sieve roster 1 [(24,8,29),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2760 : sieve roster 1 [(24,8,30),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2761 : sieve roster 1 [(24,8,31),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2762 : sieve roster 1 [(24,16,40),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2763 : sieve roster 1 [(24,24,48),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2764 : sieve roster 1 [(32,4,36),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,36}) (ds:=[0,1,2,4,8,16,24,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2765 : sieve roster 1 [(32,8,40),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2766 : sieve roster 1 [(32,16,48),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2767 : sieve roster 1 [(32,24,56),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,56}) (ds:=[0,1,2,4,8,16,24,32,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,17),(32,24,18),(32,24,19),(32,24,20),(32,24,21),(32,24,22),(32,24,23),(32,24,25),(32,24,26),(32,24,27),(32,24,28),(32,24,29),(32,24,30),(32,24,31),(32,24,33),(32,24,34),(32,24,35),(32,24,36),(32,24,37),(32,24,38),(32,24,39),(32,24,40),(32,24,41),(32,24,42),(32,24,43),(32,24,44),(32,24,45),(32,24,46),(32,24,47),(32,24,48),(32,24,49),(32,24,50),(32,24,51),(32,24,52),(32,24,53),(32,24,54),(32,24,55)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_879
  · exact L8_880
  · exact L8_881
  · exact L8_882
  · exact L8_883
  · exact L8_884
  · exact L8_885
  · exact L8_886
  · exact L8_887
  · exact L8_888
  · exact L8_889
  · exact L8_890
  · exact L8_891
  · exact L8_892
  · exact L8_893
  · exact L8_894
  · exact L8_895
  · exact L8_896
  · exact L8_897
  · exact L8_898
  · exact L8_899
  · exact L8_900
  · exact L8_901
  · exact L8_902
  · exact L8_903
  · exact L8_904
  · exact L8_905
  · exact L8_906
  · exact L8_907
  · exact L8_908
  · exact L8_909
  · exact L8_910
  · exact L8_911
  · exact L8_912
  · exact L8_913
  · exact L8_914
  · exact L8_915
theorem T7_2768 : sieve roster 1 [(32,32,64),(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,64}) (ds:=[0,1,2,4,8,16,24,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_916
  · exact L8_917
theorem T7_2770 : sieve roster 1 [(25,25,50),(24,1,25),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,25,50}) (ds:=[0,1,2,4,8,16,24,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2773 : sieve roster 1 [(26,24,50),(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,50}) (ds:=[0,1,2,4,8,16,24,26,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2774 : sieve roster 1 [(26,26,52),(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,52}) (ds:=[0,1,2,4,8,16,24,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2775 : sieve roster 1 [(24,16,40),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,40}) (ds:=[0,1,2,4,8,16,24,28,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2776 : sieve roster 1 [(24,24,48),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,48}) (ds:=[0,1,2,4,8,16,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2777 : sieve roster 1 [(28,8,36),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,36}) (ds:=[0,1,2,4,8,16,24,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2778 : sieve roster 1 [(28,16,44),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,44}) (ds:=[0,1,2,4,8,16,24,28,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2779 : sieve roster 1 [(28,24,52),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,52}) (ds:=[0,1,2,4,8,16,24,28,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_918
theorem T7_2780 : sieve roster 1 [(28,28,56),(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,56}) (ds:=[0,1,2,4,8,16,24,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,24,52),(28,28,17),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,37),(28,28,38),(28,28,39),(28,28,40),(28,28,41),(28,28,42),(28,28,43),(28,28,44),(28,28,45),(28,28,46),(28,28,47),(28,28,48),(28,28,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_919
  · exact L8_920
  · exact L8_921
  · exact L8_922
  · exact L8_923
  · exact L8_924
  · exact L8_925
  · exact L8_926
  · exact L8_927
  · exact L8_928
  · exact L8_929
  · exact L8_930
  · exact L8_931
  · exact L8_932
  · exact L8_933
  · exact L8_934
  · exact L8_935
  · exact L8_936
  · exact L8_937
  · exact L8_938
  · exact L8_939
  · exact L8_940
  · exact L8_941
  · exact L8_942
  · exact L8_943
  · exact L8_944
  · exact L8_945
  · exact L8_946
  · exact L8_947
  · exact L8_948
  · exact L8_949
  · exact L8_950
theorem T7_2787 : sieve roster 1 [(16,16,20),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,32}) (ds:=[0,1,2,4,8,16,20,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2788 : sieve roster 1 [(16,16,21),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,21,24,32}) (ds:=[0,1,2,4,8,16,21,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2789 : sieve roster 1 [(16,16,22),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,22,24,32}) (ds:=[0,1,2,4,8,16,22,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2790 : sieve roster 1 [(16,16,23),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,23,24,32}) (ds:=[0,1,2,4,8,16,23,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2791 : sieve roster 1 [(16,16,25),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,25,32}) (ds:=[0,1,2,4,8,16,24,25,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2792 : sieve roster 1 [(16,16,26),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,32}) (ds:=[0,1,2,4,8,16,24,26,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2793 : sieve roster 1 [(16,16,27),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,27,32}) (ds:=[0,1,2,4,8,16,24,27,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2794 : sieve roster 1 [(16,16,28),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2795 : sieve roster 1 [(16,16,29),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2796 : sieve roster 1 [(16,16,30),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2797 : sieve roster 1 [(16,16,31),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2811 : sieve roster 1 [(24,8,28),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,32}) (ds:=[0,1,2,4,8,16,24,28,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2812 : sieve roster 1 [(24,8,29),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,32}) (ds:=[0,1,2,4,8,16,24,29,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2813 : sieve roster 1 [(24,8,30),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,32}) (ds:=[0,1,2,4,8,16,24,30,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2814 : sieve roster 1 [(24,8,31),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,32}) (ds:=[0,1,2,4,8,16,24,31,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2815 : sieve roster 1 [(24,16,40),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2816 : sieve roster 1 [(24,24,48),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2817 : sieve roster 1 [(32,4,36),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,36}) (ds:=[0,1,2,4,8,16,24,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2818 : sieve roster 1 [(32,8,40),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2819 : sieve roster 1 [(32,16,48),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2820 : sieve roster 1 [(32,24,56),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,56}) (ds:=[0,1,2,4,8,16,24,32,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,17),(32,24,18),(32,24,19),(32,24,20),(32,24,21),(32,24,22),(32,24,23),(32,24,25),(32,24,26),(32,24,27),(32,24,28),(32,24,29),(32,24,30),(32,24,31),(32,24,33),(32,24,34),(32,24,35),(32,24,36),(32,24,37),(32,24,38),(32,24,39),(32,24,40),(32,24,41),(32,24,42),(32,24,43),(32,24,44),(32,24,45),(32,24,46),(32,24,47),(32,24,48),(32,24,49),(32,24,50),(32,24,51),(32,24,52),(32,24,53),(32,24,54),(32,24,55)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_951
  · exact L8_952
  · exact L8_953
  · exact L8_954
  · exact L8_955
  · exact L8_956
  · exact L8_957
  · exact L8_958
  · exact L8_959
  · exact L8_960
  · exact L8_961
  · exact L8_962
  · exact L8_963
  · exact L8_964
  · exact L8_965
  · exact L8_966
  · exact L8_967
  · exact L8_968
  · exact L8_969
  · exact L8_970
  · exact L8_971
  · exact L8_972
  · exact L8_973
  · exact L8_974
  · exact L8_975
  · exact L8_976
  · exact L8_977
  · exact L8_978
  · exact L8_979
  · exact L8_980
  · exact L8_981
  · exact L8_982
  · exact L8_983
  · exact L8_984
  · exact L8_985
  · exact L8_986
  · exact L8_987
theorem T7_2821 : sieve roster 1 [(32,32,64),(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,64}) (ds:=[0,1,2,4,8,16,24,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(32,32,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_988
  · exact L8_989
theorem T7_2829 : sieve roster 1 [(16,8,20),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2830 : sieve roster 1 [(16,8,21),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,21,24,40}) (ds:=[0,1,2,4,8,16,21,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2831 : sieve roster 1 [(16,8,22),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,22,24,40}) (ds:=[0,1,2,4,8,16,22,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2832 : sieve roster 1 [(16,8,23),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,23,24,40}) (ds:=[0,1,2,4,8,16,23,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2833 : sieve roster 1 [(16,16,32),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2834 : sieve roster 1 [(24,4,28),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,40}) (ds:=[0,1,2,4,8,16,24,28,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2835 : sieve roster 1 [(24,8,32),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2848 : sieve roster 1 [(24,16,26),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,40}) (ds:=[0,1,2,4,8,16,24,26,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2849 : sieve roster 1 [(24,16,27),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,27,40}) (ds:=[0,1,2,4,8,16,24,27,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2850 : sieve roster 1 [(24,16,28),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,40}) (ds:=[0,1,2,4,8,16,24,28,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_992
theorem T7_2851 : sieve roster 1 [(24,16,29),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,40}) (ds:=[0,1,2,4,8,16,24,29,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2852 : sieve roster 1 [(24,16,30),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,40}) (ds:=[0,1,2,4,8,16,24,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2853 : sieve roster 1 [(24,16,31),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,40}) (ds:=[0,1,2,4,8,16,24,31,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2854 : sieve roster 1 [(24,16,32),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,40}) (ds:=[0,1,2,4,8,16,24,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2862 : sieve roster 1 [(24,24,48),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,48}) (ds:=[0,1,2,4,8,16,24,40,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2864 : sieve roster 1 [(40,4,44),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,44}) (ds:=[0,1,2,4,8,16,24,40,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2865 : sieve roster 1 [(40,8,48),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,48}) (ds:=[0,1,2,4,8,16,24,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2866 : sieve roster 1 [(40,16,56),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,56}) (ds:=[0,1,2,4,8,16,24,40,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2867 : sieve roster 1 [(40,24,64),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,64}) (ds:=[0,1,2,4,8,16,24,40,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56),(40,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_993
  · exact L8_994
theorem T7_2868 : sieve roster 1 [(40,40,80),(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,80}) (ds:=[0,1,2,4,8,16,24,40,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56),(40,40,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_995
  · exact L8_996
theorem T7_2870 : sieve roster 1 [(8,8,12),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2871 : sieve roster 1 [(8,8,13),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,13,16,24,48}) (ds:=[0,1,2,4,8,13,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2872 : sieve roster 1 [(8,8,14),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,14,16,24,48}) (ds:=[0,1,2,4,8,14,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2873 : sieve roster 1 [(8,8,15),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,15,16,24,48}) (ds:=[0,1,2,4,8,15,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2874 : sieve roster 1 [(16,4,20),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,48}) (ds:=[0,1,2,4,8,16,20,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2881 : sieve roster 1 [(16,8,18),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,48}) (ds:=[0,1,2,4,8,16,18,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2882 : sieve roster 1 [(16,8,19),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,19,24,48}) (ds:=[0,1,2,4,8,16,19,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2883 : sieve roster 1 [(16,8,20),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,48}) (ds:=[0,1,2,4,8,16,20,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2884 : sieve roster 1 [(16,8,21),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,21,24,48}) (ds:=[0,1,2,4,8,16,21,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2885 : sieve roster 1 [(16,8,22),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,22,24,48}) (ds:=[0,1,2,4,8,16,22,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2886 : sieve roster 1 [(16,8,23),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,23,24,48}) (ds:=[0,1,2,4,8,16,23,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2887 : sieve roster 1 [(16,16,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2889 : sieve roster 1 [(24,4,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,48}) (ds:=[0,1,2,4,8,16,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2890 : sieve roster 1 [(24,8,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2891 : sieve roster 1 [(24,16,40),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,48}) (ds:=[0,1,2,4,8,16,24,40,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2904 : sieve roster 1 [(24,24,25),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,25,48}) (ds:=[0,1,2,4,8,16,24,25,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1005
theorem T7_2905 : sieve roster 1 [(24,24,26),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26,48}) (ds:=[0,1,2,4,8,16,24,26,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1006
theorem T7_2906 : sieve roster 1 [(24,24,27),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,27,48}) (ds:=[0,1,2,4,8,16,24,27,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1007
theorem T7_2907 : sieve roster 1 [(24,24,28),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28,48}) (ds:=[0,1,2,4,8,16,24,28,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1008
  · exact L8_1009
theorem T7_2908 : sieve roster 1 [(24,24,29),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,29,48}) (ds:=[0,1,2,4,8,16,24,29,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1010
theorem T7_2909 : sieve roster 1 [(24,24,30),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,30,48}) (ds:=[0,1,2,4,8,16,24,30,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1011
theorem T7_2910 : sieve roster 1 [(24,24,31),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,31,48}) (ds:=[0,1,2,4,8,16,24,31,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1012
theorem T7_2911 : sieve roster 1 [(24,24,32),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32,48}) (ds:=[0,1,2,4,8,16,24,32,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56),(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1013
  · exact L8_1014
theorem T7_2912 : sieve roster 1 [(24,24,40),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40,48}) (ds:=[0,1,2,4,8,16,24,40,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56),(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1015
  · exact L8_1016
theorem T7_2914 : sieve roster 1 [(48,2,50),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,48,50}) (ds:=[0,1,2,4,8,16,24,48,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2915 : sieve roster 1 [(48,4,52),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,48,52}) (ds:=[0,1,2,4,8,16,24,48,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2916 : sieve roster 1 [(48,8,56),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,48,56}) (ds:=[0,1,2,4,8,16,24,48,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2917 : sieve roster 1 [(48,16,64),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,48,64}) (ds:=[0,1,2,4,8,16,24,48,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_1017
theorem T7_2918 : sieve roster 1 [(48,24,72),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,48,72}) (ds:=[0,1,2,4,8,16,24,48,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56),(48,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1018
  · exact L8_1019
theorem T7_2919 : sieve roster 1 [(48,48,96),(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,48,96}) (ds:=[0,1,2,4,8,16,24,48,96]) (mx:=96) (k:=39) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56),(48,48,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_1020
  · exact L8_1021
theorem T6_696 : sieve roster 2 [(8,4,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2623
  · exact T7_2624
theorem T6_697 : sieve roster 2 [(8,8,9),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,24}) (ds:=[0,1,2,4,8,9,16,24]) (mx:=24) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2625
theorem T6_698 : sieve roster 2 [(8,8,10),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24}) (ds:=[0,1,2,4,8,10,16,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2626
  · exact T7_2627
theorem T6_700 : sieve roster 2 [(8,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2632
  · exact T7_2633
  · exact T7_2634
  · exact T7_2635
theorem T6_705 : sieve roster 2 [(16,2,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24}) (ds:=[0,1,2,4,8,16,18,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2649
  · exact T7_2650
theorem T6_706 : sieve roster 2 [(16,4,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24}) (ds:=[0,1,2,4,8,16,20,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(24,16,40),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2651
  · exact T7_2652
  · exact T7_2653
  · exact T7_2654
theorem T6_710 : sieve roster 2 [(16,8,12),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,8,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2662
  · exact T7_2663
  · exact T7_2664
  · exact T7_2665
  · exact T7_2666
  · exact T7_2667
theorem T6_714 : sieve roster 2 [(16,8,17),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,24}) (ds:=[0,1,2,4,8,16,17,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(17,16,33),(17,17,34),(24,8,32),(24,16,40),(24,17,41),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2686
  · exact T7_2687
  · exact T7_2688
  · exact T7_2689
  · exact T7_2690
  · exact T7_2691
theorem T6_715 : sieve roster 2 [(16,8,18),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24}) (ds:=[0,1,2,4,8,16,18,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,16,34),(18,18,36),(24,8,32),(24,16,40),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2692
  · exact T7_2693
  · exact T7_2694
  · exact T7_2695
  · exact T7_2696
  · exact T7_2697
theorem T6_717 : sieve roster 2 [(16,8,20),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24}) (ds:=[0,1,2,4,8,16,20,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40),(24,8,32),(24,16,40),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2704
  · exact T7_2705
  · exact T7_2706
  · exact T7_2707
  · exact T7_2708
  · exact T7_2709
theorem T6_721 : sieve roster 2 [(16,16,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32}) (ds:=[0,1,2,4,8,16,24,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(24,8,13),(24,8,14),(24,8,15),(24,8,17),(24,8,18),(24,8,19),(24,8,20),(24,8,21),(24,8,22),(24,8,23),(24,8,25),(24,8,26),(24,8,27),(24,8,28),(24,8,29),(24,8,30),(24,8,31),(24,16,40),(24,24,48),(32,4,36),(32,8,40),(32,16,48),(32,24,56),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2728
  · exact T7_2729
  · exact T7_2730
  · exact T7_2731
  · exact T7_2732
  · exact T7_2733
  · exact T7_2734
  · exact T7_2735
  · exact T7_2736
  · exact T7_2737
  · exact T7_2738
  · exact T7_2739
  · exact T7_2740
  · exact T7_2741
  · exact T7_2742
  · exact T7_2743
  · exact T7_2744
  · exact T7_2745
  · exact T7_2746
  · exact T7_2747
  · exact T7_2748
  · exact T7_2749
  · exact T7_2750
  · exact T7_2751
  · exact T7_2752
  · exact T7_2753
  · exact T7_2754
  · exact T7_2755
  · exact T7_2756
  · exact T7_2757
  · exact T7_2758
  · exact T7_2759
  · exact T7_2760
  · exact T7_2761
  · exact T7_2762
  · exact T7_2763
  · exact T7_2764
  · exact T7_2765
  · exact T7_2766
  · exact T7_2767
  · exact T7_2768
theorem T6_722 : sieve roster 2 [(24,1,25),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,25}) (ds:=[0,1,2,4,8,16,24,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,24,49),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2769
  · exact T7_2770
theorem T6_723 : sieve roster 2 [(24,2,26),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,26}) (ds:=[0,1,2,4,8,16,24,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48),(26,16,42),(26,24,50),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2771
  · exact T7_2772
  · exact T7_2773
  · exact T7_2774
theorem T6_724 : sieve roster 2 [(24,4,28),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,28}) (ds:=[0,1,2,4,8,16,24,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48),(28,8,36),(28,16,44),(28,24,52),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2775
  · exact T7_2776
  · exact T7_2777
  · exact T7_2778
  · exact T7_2779
  · exact T7_2780
end GP149
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP149
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T6_725 : sieve roster 2 [(24,8,32),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,32}) (ds:=[0,1,2,4,8,16,24,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,25),(16,16,26),(16,16,27),(16,16,28),(16,16,29),(16,16,30),(16,16,31),(24,8,13),(24,8,14),(24,8,15),(24,8,17),(24,8,18),(24,8,19),(24,8,20),(24,8,21),(24,8,22),(24,8,23),(24,8,25),(24,8,26),(24,8,27),(24,8,28),(24,8,29),(24,8,30),(24,8,31),(24,16,40),(24,24,48),(32,4,36),(32,8,40),(32,16,48),(32,24,56),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2781
  · exact T7_2782
  · exact T7_2783
  · exact T7_2784
  · exact T7_2785
  · exact T7_2786
  · exact T7_2787
  · exact T7_2788
  · exact T7_2789
  · exact T7_2790
  · exact T7_2791
  · exact T7_2792
  · exact T7_2793
  · exact T7_2794
  · exact T7_2795
  · exact T7_2796
  · exact T7_2797
  · exact T7_2798
  · exact T7_2799
  · exact T7_2800
  · exact T7_2801
  · exact T7_2802
  · exact T7_2803
  · exact T7_2804
  · exact T7_2805
  · exact T7_2806
  · exact T7_2807
  · exact T7_2808
  · exact T7_2809
  · exact T7_2810
  · exact T7_2811
  · exact T7_2812
  · exact T7_2813
  · exact T7_2814
  · exact T7_2815
  · exact T7_2816
  · exact T7_2817
  · exact T7_2818
  · exact T7_2819
  · exact T7_2820
  · exact T7_2821
theorem T6_726 : sieve roster 2 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,40}) (ds:=[0,1,2,4,8,16,24,40]) (mx:=40) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,12),(16,8,13),(16,8,14),(16,8,15),(16,8,17),(16,8,18),(16,8,19),(16,8,20),(16,8,21),(16,8,22),(16,8,23),(16,16,32),(24,4,28),(24,8,32),(24,16,12),(24,16,13),(24,16,14),(24,16,15),(24,16,17),(24,16,18),(24,16,19),(24,16,20),(24,16,21),(24,16,22),(24,16,23),(24,16,25),(24,16,26),(24,16,27),(24,16,28),(24,16,29),(24,16,30),(24,16,31),(24,16,32),(24,16,33),(24,16,34),(24,16,35),(24,16,36),(24,16,37),(24,16,38),(24,16,39),(24,24,48),(40,2,42),(40,4,44),(40,8,48),(40,16,56),(40,24,64),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2822
  · exact T7_2823
  · exact T7_2824
  · exact T7_2825
  · exact T7_2826
  · exact T7_2827
  · exact T7_2828
  · exact T7_2829
  · exact T7_2830
  · exact T7_2831
  · exact T7_2832
  · exact T7_2833
  · exact T7_2834
  · exact T7_2835
  · exact T7_2836
  · exact T7_2837
  · exact T7_2838
  · exact T7_2839
  · exact T7_2840
  · exact T7_2841
  · exact T7_2842
  · exact T7_2843
  · exact T7_2844
  · exact T7_2845
  · exact T7_2846
  · exact T7_2847
  · exact T7_2848
  · exact T7_2849
  · exact T7_2850
  · exact T7_2851
  · exact T7_2852
  · exact T7_2853
  · exact T7_2854
  · exact T7_2855
  · exact T7_2856
  · exact T7_2857
  · exact T7_2858
  · exact T7_2859
  · exact T7_2860
  · exact T7_2861
  · exact T7_2862
  · exact T7_2863
  · exact T7_2864
  · exact T7_2865
  · exact T7_2866
  · exact T7_2867
  · exact T7_2868
theorem T6_727 : sieve roster 2 [(24,24,48),(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24,48}) (ds:=[0,1,2,4,8,16,24,48]) (mx:=48) (k:=27) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(16,4,20),(16,8,11),(16,8,12),(16,8,13),(16,8,14),(16,8,15),(16,8,17),(16,8,18),(16,8,19),(16,8,20),(16,8,21),(16,8,22),(16,8,23),(16,16,32),(24,2,26),(24,4,28),(24,8,32),(24,16,40),(24,24,11),(24,24,12),(24,24,13),(24,24,14),(24,24,15),(24,24,17),(24,24,18),(24,24,19),(24,24,20),(24,24,21),(24,24,22),(24,24,23),(24,24,25),(24,24,26),(24,24,27),(24,24,28),(24,24,29),(24,24,30),(24,24,31),(24,24,32),(24,24,40),(48,1,49),(48,2,50),(48,4,52),(48,8,56),(48,16,64),(48,24,72),(48,48,96)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2869
  · exact T7_2870
  · exact T7_2871
  · exact T7_2872
  · exact T7_2873
  · exact T7_2874
  · exact T7_2875
  · exact T7_2876
  · exact T7_2877
  · exact T7_2878
  · exact T7_2879
  · exact T7_2880
  · exact T7_2881
  · exact T7_2882
  · exact T7_2883
  · exact T7_2884
  · exact T7_2885
  · exact T7_2886
  · exact T7_2887
  · exact T7_2888
  · exact T7_2889
  · exact T7_2890
  · exact T7_2891
  · exact T7_2892
  · exact T7_2893
  · exact T7_2894
  · exact T7_2895
  · exact T7_2896
  · exact T7_2897
  · exact T7_2898
  · exact T7_2899
  · exact T7_2900
  · exact T7_2901
  · exact T7_2902
  · exact T7_2903
  · exact T7_2904
  · exact T7_2905
  · exact T7_2906
  · exact T7_2907
  · exact T7_2908
  · exact T7_2909
  · exact T7_2910
  · exact T7_2911
  · exact T7_2912
  · exact T7_2913
  · exact T7_2914
  · exact T7_2915
  · exact T7_2916
  · exact T7_2917
  · exact T7_2918
  · exact T7_2919
theorem T5_149 : sieve roster 3 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,24}) (ds:=[0,1,2,4,8,16,24]) (mx:=24) (k:=17) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,2,10),(8,4,12),(8,8,9),(8,8,10),(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(16,1,17),(16,2,18),(16,4,20),(16,8,9),(16,8,10),(16,8,11),(16,8,12),(16,8,13),(16,8,14),(16,8,15),(16,8,17),(16,8,18),(16,8,19),(16,8,20),(16,8,21),(16,8,22),(16,8,23),(16,16,32),(24,1,25),(24,2,26),(24,4,28),(24,8,32),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_695
  · exact T6_696
  · exact T6_697
  · exact T6_698
  · exact T6_699
  · exact T6_700
  · exact T6_701
  · exact T6_702
  · exact T6_703
  · exact T6_704
  · exact T6_705
  · exact T6_706
  · exact T6_707
  · exact T6_708
  · exact T6_709
  · exact T6_710
  · exact T6_711
  · exact T6_712
  · exact T6_713
  · exact T6_714
  · exact T6_715
  · exact T6_716
  · exact T6_717
  · exact T6_718
  · exact T6_719
  · exact T6_720
  · exact T6_721
  · exact T6_722
  · exact T6_723
  · exact T6_724
  · exact T6_725
  · exact T6_726
  · exact T6_727
theorem row5_149 : sieve roster 3 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_149
end GP149
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_131 : sieve roster 3 [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP131.row5_131
theorem row5_149 : sieve roster 3 [(16,8,24),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP149.row5_149
#print axioms row5_150
end MF25.ChapterSix.Table56
end
