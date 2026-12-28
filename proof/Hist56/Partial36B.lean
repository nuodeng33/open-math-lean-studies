module
public import Hist56.Cuts
public import Hist56.Partial36A
import all Mathlib.Data.List.Sort

@[expose] public section

-- LeanSlice036_3.lean
section
namespace MF25.ChapterSix.Table56
namespace GP148
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(8,8,11),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 11 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_672 : sieve roster 2 [(8,8,11),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem B1 : gpK [(8,8,13),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 13 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_674 : sieve roster 2 [(8,8,13),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B1
theorem B2 : gpK [(8,8,14),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 14 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_675 : sieve roster 2 [(8,8,14),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B2
theorem B3 : gpK [(8,8,15),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 15 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_676 : sieve roster 2 [(8,8,15),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B3
theorem C0 : cash [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16,20} 16 2 18 ≤ 4 := (cost_cut {0,1,2,4,8,16,20} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(16,2,18),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F0
theorem T6_677 : sieve roster 2 [(16,2,18),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,8,16,20} 16 4 10 ≤ 3 := (cost_forced {0,1,2,4,8,16,20} 16 4 10).trans (by decide +kernel)
theorem C2 : cash [(16,4,10),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F1
theorem T6_678 : sieve roster 2 [(16,4,10),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,16,20} 16 4 11 ≤ 3 := (cost_forced {0,1,2,4,8,16,20} 16 4 11).trans (by decide +kernel)
theorem C3 : cash [(16,4,11),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F2
theorem T6_679 : sieve roster 2 [(16,4,11),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,16,20} 16 4 12 ≤ 4 := (cost_forced {0,1,2,4,8,16,20} 16 4 12).trans (by decide +kernel)
theorem C4 : cash [(16,4,12),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F3
theorem T6_680 : sieve roster 2 [(16,4,12),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,16,20} 16 4 13 ≤ 4 := (cost_forced {0,1,2,4,8,16,20} 16 4 13).trans (by decide +kernel)
theorem C5 : cash [(16,4,13),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F4
theorem T6_681 : sieve roster 2 [(16,4,13),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,16,20} 16 4 14 ≤ 4 := (cost_forced {0,1,2,4,8,16,20} 16 4 14).trans (by decide +kernel)
theorem C6 : cash [(16,4,14),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F5
theorem T6_682 : sieve roster 2 [(16,4,14),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,16,20} 16 4 15 ≤ 4 := (cost_forced {0,1,2,4,8,16,20} 16 4 15).trans (by decide +kernel)
theorem C7 : cash [(16,4,15),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F6
theorem T6_683 : sieve roster 2 [(16,4,15),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem B4 : gpK [(16,4,19),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 4 19 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_686 : sieve roster 2 [(16,4,19),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B4
theorem F7 : fee56 {0,1,2,4,8,16,20} 20 1 21 ≤ 4 := (cost_cut {0,1,2,4,8,16,20} 20 1 21 2 (by decide +kernel)).trans (by decide +kernel)
theorem C8 : cash [(20,1,21),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F7
theorem T6_689 : sieve roster 2 [(20,1,21),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,16,20} 16 4 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,20} 16 4 17).trans (by decide +kernel)
theorem C9 : cash [(16,4,17),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F8
theorem F9 : fee56 {0,1,2,4,8,16,17,20} 20 17 37 ≤ 11 := (cost_basic {0,1,2,4,8,16,17,20} 20 17 37).trans (by decide +kernel)
theorem C10 : cash [(20,17,37),(16,4,17),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,20}) (by decide +kernel) C9 F9
theorem T7_2533 : sieve roster 1 [(20,17,37),(16,4,17),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,16,20} 20 2 22 ≤ 5 := (cost_cut {0,1,2,4,8,16,20} 20 2 22 4 (by decide +kernel)).trans (by decide +kernel)
theorem C11 : cash [(20,2,22),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,20}) (by decide +kernel) C0 F10
theorem F11 : fee56 {0,1,2,4,8,16,20,22} 22 20 42 ≤ 11 := (cost_basic {0,1,2,4,8,16,20,22} 22 20 42).trans (by decide +kernel)
theorem C12 : cash [(22,20,42),(20,2,22),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,22}) (by decide +kernel) C11 F11
theorem T7_2550 : sieve roster 1 [(22,20,42),(20,2,22),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,8,16,20,36} 20 16 13 ≤ 2 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 13).trans (by decide +kernel)
theorem C14 : cash [(20,16,13),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 27 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F12
theorem T7_2564 : sieve roster 1 [(20,16,13),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,16,20,36} 20 16 14 ≤ 2 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 14).trans (by decide +kernel)
theorem C15 : cash [(20,16,14),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 27 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F13
theorem T7_2565 : sieve roster 1 [(20,16,14),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,16,20,36} 20 16 15 ≤ 2 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 15).trans (by decide +kernel)
theorem C16 : cash [(20,16,15),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 27 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F14
theorem T7_2566 : sieve roster 1 [(20,16,15),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,16,20,36} 20 16 17 ≤ 3 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 17).trans (by decide +kernel)
theorem C17 : cash [(20,16,17),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F15
theorem T7_2567 : sieve roster 1 [(20,16,17),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,16,20,36} 20 16 18 ≤ 4 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 18).trans (by decide +kernel)
theorem C18 : cash [(20,16,18),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F16
theorem T7_2568 : sieve roster 1 [(20,16,18),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,16,20,36} 20 16 19 ≤ 4 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 19).trans (by decide +kernel)
theorem C19 : cash [(20,16,19),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F17
theorem T7_2569 : sieve roster 1 [(20,16,19),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,16,20,36} 20 16 21 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 21).trans (by decide +kernel)
theorem C20 : cash [(20,16,21),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F18
theorem T7_2570 : sieve roster 1 [(20,16,21),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,16,20,36} 20 16 22 ≤ 6 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 22).trans (by decide +kernel)
theorem C21 : cash [(20,16,22),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F19
theorem T7_2571 : sieve roster 1 [(20,16,22),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,16,20,36} 20 16 23 ≤ 6 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 23).trans (by decide +kernel)
theorem C22 : cash [(20,16,23),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F20
theorem T7_2572 : sieve roster 1 [(20,16,23),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,16,20,36} 20 16 24 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 24).trans (by decide +kernel)
theorem C23 : cash [(20,16,24),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F21
theorem T7_2573 : sieve roster 1 [(20,16,24),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,16,20,36} 20 16 25 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 25).trans (by decide +kernel)
theorem C24 : cash [(20,16,25),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F22
theorem T7_2574 : sieve roster 1 [(20,16,25),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,16,20,36} 20 16 26 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 26).trans (by decide +kernel)
theorem C25 : cash [(20,16,26),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F23
theorem T7_2575 : sieve roster 1 [(20,16,26),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,16,20,36} 20 16 27 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,36} 20 16 27).trans (by decide +kernel)
theorem C26 : cash [(20,16,27),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,36}) (by decide +kernel) C13 F24
theorem T7_2576 : sieve roster 1 [(20,16,27),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem B5 : gpK [(20,16,29),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 16 29 [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2578 : sieve roster 1 [(20,16,29),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem B6 : gpK [(20,16,30),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 16 30 [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2579 : sieve roster 1 [(20,16,30),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem B7 : gpK [(20,16,31),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 16 31 [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2580 : sieve roster 1 [(20,16,31),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B7
theorem B8 : gpK [(20,16,33),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 16 33 [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2582 : sieve roster 1 [(20,16,33),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B8
theorem B9 : gpK [(20,16,34),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 16 34 [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2583 : sieve roster 1 [(20,16,34),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B9
theorem B10 : gpK [(20,16,35),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 16 35 [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2584 : sieve roster 1 [(20,16,35),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B10
theorem C27 : cash [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F25 : fee56 {0,1,2,4,8,16,20,40} 20 20 12 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 12).trans (by decide +kernel)
theorem C28 : cash [(20,20,12),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F25
theorem T7_2596 : sieve roster 1 [(20,20,12),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,16,20,40} 20 20 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 13).trans (by decide +kernel)
theorem C29 : cash [(20,20,13),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F26
theorem T7_2597 : sieve roster 1 [(20,20,13),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,16,20,40} 20 20 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 14).trans (by decide +kernel)
theorem C30 : cash [(20,20,14),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F27
theorem T7_2598 : sieve roster 1 [(20,20,14),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,16,20,40} 20 20 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 15).trans (by decide +kernel)
theorem C31 : cash [(20,20,15),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F28
theorem T7_2599 : sieve roster 1 [(20,20,15),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,16,20,40} 20 20 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 17).trans (by decide +kernel)
theorem C32 : cash [(20,20,17),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F29
theorem T7_2600 : sieve roster 1 [(20,20,17),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,16,20,40} 20 20 18 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 18).trans (by decide +kernel)
theorem C33 : cash [(20,20,18),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F30
theorem T7_2601 : sieve roster 1 [(20,20,18),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,8,16,20,40} 20 20 19 ≤ 5 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 19).trans (by decide +kernel)
theorem C34 : cash [(20,20,19),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F31
theorem T7_2602 : sieve roster 1 [(20,20,19),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,16,20,40} 20 20 21 ≤ 6 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 21).trans (by decide +kernel)
theorem C35 : cash [(20,20,21),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F32
end GP148
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP148
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2603 : sieve roster 1 [(20,20,21),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem B11 : gpK [(20,20,25),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 20 25 [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2607 : sieve roster 1 [(20,20,25),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B11
theorem B12 : gpK [(20,20,26),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 20 26 [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2608 : sieve roster 1 [(20,20,26),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B12
theorem B13 : gpK [(20,20,27),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 20 27 [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2609 : sieve roster 1 [(20,20,27),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B13
theorem B14 : gpK [(20,20,29),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 20 29 [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2611 : sieve roster 1 [(20,20,29),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B14
theorem B15 : gpK [(20,20,30),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 20 30 [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2612 : sieve roster 1 [(20,20,30),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B15
theorem B16 : gpK [(20,20,31),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 20 31 [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2613 : sieve roster 1 [(20,20,31),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B16
theorem F33 : fee56 {0,1,2,4,8,16,20,40} 40 2 42 ≤ 6 := (cost_cut {0,1,2,4,8,16,20,40} 40 2 42 4 (by decide +kernel)).trans (by decide +kernel)
theorem C36 : cash [(40,2,42),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F33
theorem T7_2616 : sieve roster 1 [(40,2,42),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem C37 : cash [(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem L8_776 : sieve roster 0 [(28,28,56),(28,20,48),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_777 : sieve roster 0 [(28,20,48),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_778 : sieve roster 0 [(28,28,17),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_779 : sieve roster 0 [(28,28,18),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_780 : sieve roster 0 [(28,28,19),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_781 : sieve roster 0 [(28,28,21),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_782 : sieve roster 0 [(28,28,22),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_783 : sieve roster 0 [(28,28,23),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_784 : sieve roster 0 [(28,28,24),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_785 : sieve roster 0 [(28,28,25),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_786 : sieve roster 0 [(28,28,26),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_787 : sieve roster 0 [(28,28,27),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_788 : sieve roster 0 [(28,28,29),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_789 : sieve roster 0 [(28,28,30),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_790 : sieve roster 0 [(28,28,31),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_791 : sieve roster 0 [(28,28,32),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_792 : sieve roster 0 [(28,28,33),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_793 : sieve roster 0 [(28,28,34),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_794 : sieve roster 0 [(28,28,35),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_795 : sieve roster 0 [(28,28,36),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_796 : sieve roster 0 [(28,28,37),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_797 : sieve roster 0 [(28,28,38),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_798 : sieve roster 0 [(28,28,39),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_799 : sieve roster 0 [(28,28,40),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_800 : sieve roster 0 [(28,28,44),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_801 : sieve roster 0 [(28,28,48),(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_807 : sieve roster 0 [(36,20,17),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_808 : sieve roster 0 [(36,20,18),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_809 : sieve roster 0 [(36,20,19),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_810 : sieve roster 0 [(36,20,21),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_811 : sieve roster 0 [(36,20,22),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_812 : sieve roster 0 [(36,20,23),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_813 : sieve roster 0 [(36,20,24),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_814 : sieve roster 0 [(36,20,25),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_815 : sieve roster 0 [(36,20,26),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_816 : sieve roster 0 [(36,20,27),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_817 : sieve roster 0 [(36,20,28),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_818 : sieve roster 0 [(36,20,29),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_819 : sieve roster 0 [(36,20,30),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_820 : sieve roster 0 [(36,20,31),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_821 : sieve roster 0 [(36,20,32),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_822 : sieve roster 0 [(36,20,33),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_823 : sieve roster 0 [(36,20,34),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_824 : sieve roster 0 [(36,20,35),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_825 : sieve roster 0 [(36,20,37),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_826 : sieve roster 0 [(36,20,38),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_827 : sieve roster 0 [(36,20,39),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_828 : sieve roster 0 [(36,20,40),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_829 : sieve roster 0 [(36,20,41),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_830 : sieve roster 0 [(36,20,42),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_831 : sieve roster 0 [(36,20,43),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_832 : sieve roster 0 [(36,20,44),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_833 : sieve roster 0 [(36,20,45),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_834 : sieve roster 0 [(36,20,46),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_835 : sieve roster 0 [(36,20,47),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_836 : sieve roster 0 [(36,20,48),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_837 : sieve roster 0 [(36,20,49),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_838 : sieve roster 0 [(36,20,50),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_839 : sieve roster 0 [(36,20,51),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_840 : sieve roster 0 [(36,20,52),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_841 : sieve roster 0 [(36,20,53),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_842 : sieve roster 0 [(36,20,54),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_843 : sieve roster 0 [(36,20,55),(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_844 : sieve roster 0 [(36,20,56),(36,36,72),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_845 : sieve roster 0 [(36,36,56),(36,36,72),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F34 : fee56 {0,1,2,4,8,16,20,40} 20 20 22 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 22).trans (by decide +kernel)
theorem C38 : cash [(20,20,22),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F34
theorem F35 : fee56 {0,1,2,4,8,16,20,22,40} 40 16 56 ≤ 11 := (cost_basic {0,1,2,4,8,16,20,22,40} 40 16 56).trans (by decide +kernel)
theorem C39 : cash [(40,16,56),(20,20,22),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 44 := tab_cons (D:={0,1,2,4,8,16,20,22,40}) (by decide +kernel) C38 F35
theorem L8_852 : sieve roster 0 [(40,16,56),(20,20,22),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C39 (by decide +kernel)
theorem F36 : fee56 {0,1,2,4,8,16,20,40} 20 20 23 ≤ 7 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 23).trans (by decide +kernel)
theorem C40 : cash [(20,20,23),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F36
theorem F37 : fee56 {0,1,2,4,8,16,20,23,40} 40 16 56 ≤ 11 := (cost_basic {0,1,2,4,8,16,20,23,40} 40 16 56).trans (by decide +kernel)
theorem C41 : cash [(40,16,56),(20,20,23),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 44 := tab_cons (D:={0,1,2,4,8,16,20,23,40}) (by decide +kernel) C40 F37
theorem L8_853 : sieve roster 0 [(40,16,56),(20,20,23),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C41 (by decide +kernel)
theorem F38 : fee56 {0,1,2,4,8,16,20,40} 20 20 24 ≤ 8 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 24).trans (by decide +kernel)
theorem C42 : cash [(20,20,24),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F38
theorem F39 : fee56 {0,1,2,4,8,16,20,24,40} 40 16 56 ≤ 11 := (cost_basic {0,1,2,4,8,16,20,24,40} 40 16 56).trans (by decide +kernel)
theorem C43 : cash [(40,16,56),(20,20,24),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,8,16,20,24,40}) (by decide +kernel) C42 F39
theorem L8_854 : sieve roster 0 [(40,16,56),(20,20,24),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C43 (by decide +kernel)
theorem L8_858 : sieve roster 0 [(28,28,56),(20,20,28),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F40 : fee56 {0,1,2,4,8,16,20,40} 20 20 28 ≤ 9 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 28).trans (by decide +kernel)
theorem C44 : cash [(20,20,28),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F40
theorem F41 : fee56 {0,1,2,4,8,16,20,28,40} 40 16 56 ≤ 11 := (cost_basic {0,1,2,4,8,16,20,28,40} 40 16 56).trans (by decide +kernel)
theorem C45 : cash [(40,16,56),(20,20,28),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,20,28,40}) (by decide +kernel) C44 F41
theorem L8_859 : sieve roster 0 [(40,16,56),(20,20,28),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C45 (by decide +kernel)
theorem F42 : fee56 {0,1,2,4,8,16,20,40} 20 20 32 ≤ 9 := (cost_forced {0,1,2,4,8,16,20,40} 20 20 32).trans (by decide +kernel)
theorem C46 : cash [(20,20,32),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,16,20,40}) (by decide +kernel) C27 F42
theorem F43 : fee56 {0,1,2,4,8,16,20,32,40} 40 16 56 ≤ 11 := (cost_basic {0,1,2,4,8,16,20,32,40} 40 16 56).trans (by decide +kernel)
theorem C47 : cash [(40,16,56),(20,20,32),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,16,20,32,40}) (by decide +kernel) C46 F43
theorem L8_863 : sieve roster 0 [(40,16,56),(20,20,32),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C47 (by decide +kernel)
theorem L8_864 : sieve roster 0 [(36,20,56),(20,20,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_865 : sieve roster 0 [(40,16,56),(20,20,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem C48 : cash [(40,16,56),(40,20,60),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_866 : sieve roster 0 [(40,16,56),(40,20,60),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C48 (by decide +kernel)
theorem L8_867 : sieve roster 0 [(40,20,56),(40,20,60),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end GP148
end MF25.ChapterSix.Table56
end

-- LeanSlice036_4.lean
section
namespace MF25.ChapterSix.Table56
namespace GP148
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem L8_868 : sieve roster 0 [(40,16,56),(40,40,80),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_869 : sieve roster 0 [(40,40,56),(40,40,80),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_2509 : sieve roster 1 [(20,20,40),(8,4,12),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2510 : sieve roster 1 [(20,20,40),(8,8,10),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,40}) (ds:=[0,1,2,4,8,10,16,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2513 : sieve roster 1 [(20,16,36),(8,8,12),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2514 : sieve roster 1 [(20,20,40),(8,8,12),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2534 : sieve roster 1 [(20,20,40),(16,4,17),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,20,40}) (ds:=[0,1,2,4,8,16,17,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2535 : sieve roster 1 [(20,18,38),(16,4,18),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,20,38}) (ds:=[0,1,2,4,8,16,18,20,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2536 : sieve roster 1 [(20,20,40),(16,4,18),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,20,40}) (ds:=[0,1,2,4,8,16,18,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2539 : sieve roster 1 [(20,20,40),(16,8,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2540 : sieve roster 1 [(24,16,40),(16,8,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2541 : sieve roster 1 [(24,20,44),(16,8,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,44}) (ds:=[0,1,2,4,8,16,20,24,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2542 : sieve roster 1 [(24,24,48),(16,8,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,48}) (ds:=[0,1,2,4,8,16,20,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2543 : sieve roster 1 [(20,16,36),(16,16,32),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,36}) (ds:=[0,1,2,4,8,16,20,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2544 : sieve roster 1 [(20,20,40),(16,16,32),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2545 : sieve roster 1 [(32,8,40),(16,16,32),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2546 : sieve roster 1 [(32,16,48),(16,16,32),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,48}) (ds:=[0,1,2,4,8,16,20,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2547 : sieve roster 1 [(32,20,52),(16,16,32),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,52}) (ds:=[0,1,2,4,8,16,20,32,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2548 : sieve roster 1 [(32,32,64),(16,16,32),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,64}) (ds:=[0,1,2,4,8,16,20,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2551 : sieve roster 1 [(22,22,44),(20,2,22),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,22,44}) (ds:=[0,1,2,4,8,16,20,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2552 : sieve roster 1 [(20,20,40),(20,4,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2553 : sieve roster 1 [(24,16,40),(20,4,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2554 : sieve roster 1 [(24,20,44),(20,4,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,44}) (ds:=[0,1,2,4,8,16,20,24,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2555 : sieve roster 1 [(24,24,48),(20,4,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,48}) (ds:=[0,1,2,4,8,16,20,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2556 : sieve roster 1 [(20,16,36),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,36}) (ds:=[0,1,2,4,8,16,20,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2557 : sieve roster 1 [(20,20,40),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,40}) (ds:=[0,1,2,4,8,16,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2558 : sieve roster 1 [(28,8,36),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,36}) (ds:=[0,1,2,4,8,16,20,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2559 : sieve roster 1 [(28,16,44),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,44}) (ds:=[0,1,2,4,8,16,20,28,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2560 : sieve roster 1 [(28,20,48),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,48}) (ds:=[0,1,2,4,8,16,20,28,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_776
theorem T7_2561 : sieve roster 1 [(28,28,56),(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,56}) (ds:=[0,1,2,4,8,16,20,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,20,48),(28,28,17),(28,28,18),(28,28,19),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,37),(28,28,38),(28,28,39),(28,28,40),(28,28,44),(28,28,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_777
  · exact L8_778
  · exact L8_779
  · exact L8_780
  · exact L8_781
  · exact L8_782
  · exact L8_783
  · exact L8_784
  · exact L8_785
  · exact L8_786
  · exact L8_787
  · exact L8_788
  · exact L8_789
  · exact L8_790
  · exact L8_791
  · exact L8_792
  · exact L8_793
  · exact L8_794
  · exact L8_795
  · exact L8_796
  · exact L8_797
  · exact L8_798
  · exact L8_799
  · exact L8_800
  · exact L8_801
theorem T7_2562 : sieve roster 1 [(16,16,32),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,36}) (ds:=[0,1,2,4,8,16,20,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2563 : sieve roster 1 [(20,8,28),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,36}) (ds:=[0,1,2,4,8,16,20,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2577 : sieve roster 1 [(20,16,28),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,36}) (ds:=[0,1,2,4,8,16,20,28,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2581 : sieve roster 1 [(20,16,32),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,36}) (ds:=[0,1,2,4,8,16,20,32,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2585 : sieve roster 1 [(20,20,40),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,40}) (ds:=[0,1,2,4,8,16,20,36,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2586 : sieve roster 1 [(36,4,40),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,40}) (ds:=[0,1,2,4,8,16,20,36,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2587 : sieve roster 1 [(36,8,44),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,44}) (ds:=[0,1,2,4,8,16,20,36,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2588 : sieve roster 1 [(36,16,52),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,52}) (ds:=[0,1,2,4,8,16,20,36,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2589 : sieve roster 1 [(36,20,56),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,56}) (ds:=[0,1,2,4,8,16,20,36,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,17),(36,20,18),(36,20,19),(36,20,21),(36,20,22),(36,20,23),(36,20,24),(36,20,25),(36,20,26),(36,20,27),(36,20,28),(36,20,29),(36,20,30),(36,20,31),(36,20,32),(36,20,33),(36,20,34),(36,20,35),(36,20,37),(36,20,38),(36,20,39),(36,20,40),(36,20,41),(36,20,42),(36,20,43),(36,20,44),(36,20,45),(36,20,46),(36,20,47),(36,20,48),(36,20,49),(36,20,50),(36,20,51),(36,20,52),(36,20,53),(36,20,54),(36,20,55)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_807
  · exact L8_808
  · exact L8_809
  · exact L8_810
  · exact L8_811
  · exact L8_812
  · exact L8_813
  · exact L8_814
  · exact L8_815
  · exact L8_816
  · exact L8_817
  · exact L8_818
  · exact L8_819
  · exact L8_820
  · exact L8_821
  · exact L8_822
  · exact L8_823
  · exact L8_824
  · exact L8_825
  · exact L8_826
  · exact L8_827
  · exact L8_828
  · exact L8_829
  · exact L8_830
  · exact L8_831
  · exact L8_832
  · exact L8_833
  · exact L8_834
  · exact L8_835
  · exact L8_836
  · exact L8_837
  · exact L8_838
  · exact L8_839
  · exact L8_840
  · exact L8_841
  · exact L8_842
  · exact L8_843
theorem T7_2590 : sieve roster 1 [(36,36,72),(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,72}) (ds:=[0,1,2,4,8,16,20,36,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56),(36,36,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_844
  · exact L8_845
theorem T7_2591 : sieve roster 1 [(16,8,24),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2592 : sieve roster 1 [(16,16,32),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2593 : sieve roster 1 [(20,4,24),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2594 : sieve roster 1 [(20,8,28),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,40}) (ds:=[0,1,2,4,8,16,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2595 : sieve roster 1 [(20,16,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,40}) (ds:=[0,1,2,4,8,16,20,36,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2604 : sieve roster 1 [(20,20,22),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,22,40}) (ds:=[0,1,2,4,8,16,20,22,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_852
theorem T7_2605 : sieve roster 1 [(20,20,23),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,23,40}) (ds:=[0,1,2,4,8,16,20,23,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_853
theorem T7_2606 : sieve roster 1 [(20,20,24),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24,40}) (ds:=[0,1,2,4,8,16,20,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_854
theorem T7_2610 : sieve roster 1 [(20,20,28),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28,40}) (ds:=[0,1,2,4,8,16,20,28,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_858
  · exact L8_859
theorem T7_2614 : sieve roster 1 [(20,20,32),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32,40}) (ds:=[0,1,2,4,8,16,20,32,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_863
theorem T7_2615 : sieve roster 1 [(20,20,36),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36,40}) (ds:=[0,1,2,4,8,16,20,36,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56),(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_864
  · exact L8_865
theorem T7_2617 : sieve roster 1 [(40,4,44),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,40,44}) (ds:=[0,1,2,4,8,16,20,40,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2618 : sieve roster 1 [(40,8,48),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,40,48}) (ds:=[0,1,2,4,8,16,20,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
end GP148
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP148
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2619 : sieve roster 1 [(40,16,56),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,40,56}) (ds:=[0,1,2,4,8,16,20,40,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2620 : sieve roster 1 [(40,20,60),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,40,60}) (ds:=[0,1,2,4,8,16,20,40,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56),(40,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_866
  · exact L8_867
theorem T7_2621 : sieve roster 1 [(40,40,80),(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,40,80}) (ds:=[0,1,2,4,8,16,20,40,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56),(40,40,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_868
  · exact L8_869
theorem T6_670 : sieve roster 2 [(8,4,12),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2509
theorem T6_671 : sieve roster 2 [(8,8,10),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20}) (ds:=[0,1,2,4,8,10,16,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2510
theorem T6_673 : sieve roster 2 [(8,8,12),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2513
  · exact T7_2514
theorem T6_684 : sieve roster 2 [(16,4,17),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,20}) (ds:=[0,1,2,4,8,16,17,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,17,37),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2533
  · exact T7_2534
theorem T6_685 : sieve roster 2 [(16,4,18),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,20}) (ds:=[0,1,2,4,8,16,18,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,18,38),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2535
  · exact T7_2536
theorem T6_687 : sieve roster 2 [(16,8,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24}) (ds:=[0,1,2,4,8,16,20,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(24,16,40),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2539
  · exact T7_2540
  · exact T7_2541
  · exact T7_2542
theorem T6_688 : sieve roster 2 [(16,16,32),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,32}) (ds:=[0,1,2,4,8,16,20,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40),(32,8,40),(32,16,48),(32,20,52),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2543
  · exact T7_2544
  · exact T7_2545
  · exact T7_2546
  · exact T7_2547
  · exact T7_2548
theorem T6_690 : sieve roster 2 [(20,2,22),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,22}) (ds:=[0,1,2,4,8,16,20,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,20,42),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2550
  · exact T7_2551
theorem T6_691 : sieve roster 2 [(20,4,24),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,24}) (ds:=[0,1,2,4,8,16,20,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(24,16,40),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2552
  · exact T7_2553
  · exact T7_2554
  · exact T7_2555
theorem T6_692 : sieve roster 2 [(20,8,28),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,28}) (ds:=[0,1,2,4,8,16,20,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40),(28,8,36),(28,16,44),(28,20,48),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2556
  · exact T7_2557
  · exact T7_2558
  · exact T7_2559
  · exact T7_2560
  · exact T7_2561
theorem T6_693 : sieve roster 2 [(20,16,36),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,36}) (ds:=[0,1,2,4,8,16,20,36]) (mx:=36) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,8,28),(20,16,13),(20,16,14),(20,16,15),(20,16,17),(20,16,18),(20,16,19),(20,16,21),(20,16,22),(20,16,23),(20,16,24),(20,16,25),(20,16,26),(20,16,27),(20,16,28),(20,16,29),(20,16,30),(20,16,31),(20,16,32),(20,16,33),(20,16,34),(20,16,35),(20,20,40),(36,4,40),(36,8,44),(36,16,52),(36,20,56),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2562
  · exact T7_2563
  · exact T7_2564
  · exact T7_2565
  · exact T7_2566
  · exact T7_2567
  · exact T7_2568
  · exact T7_2569
  · exact T7_2570
  · exact T7_2571
  · exact T7_2572
  · exact T7_2573
  · exact T7_2574
  · exact T7_2575
  · exact T7_2576
  · exact T7_2577
  · exact T7_2578
  · exact T7_2579
  · exact T7_2580
  · exact T7_2581
  · exact T7_2582
  · exact T7_2583
  · exact T7_2584
  · exact T7_2585
  · exact T7_2586
  · exact T7_2587
  · exact T7_2588
  · exact T7_2589
  · exact T7_2590
theorem T6_694 : sieve roster 2 [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20,40}) (ds:=[0,1,2,4,8,16,20,40]) (mx:=40) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,32),(20,4,24),(20,8,28),(20,16,36),(20,20,12),(20,20,13),(20,20,14),(20,20,15),(20,20,17),(20,20,18),(20,20,19),(20,20,21),(20,20,22),(20,20,23),(20,20,24),(20,20,25),(20,20,26),(20,20,27),(20,20,28),(20,20,29),(20,20,30),(20,20,31),(20,20,32),(20,20,36),(40,2,42),(40,4,44),(40,8,48),(40,16,56),(40,20,60),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2591
  · exact T7_2592
  · exact T7_2593
  · exact T7_2594
  · exact T7_2595
  · exact T7_2596
  · exact T7_2597
  · exact T7_2598
  · exact T7_2599
  · exact T7_2600
  · exact T7_2601
  · exact T7_2602
  · exact T7_2603
  · exact T7_2604
  · exact T7_2605
  · exact T7_2606
  · exact T7_2607
  · exact T7_2608
  · exact T7_2609
  · exact T7_2610
  · exact T7_2611
  · exact T7_2612
  · exact T7_2613
  · exact T7_2614
  · exact T7_2615
  · exact T7_2616
  · exact T7_2617
  · exact T7_2618
  · exact T7_2619
  · exact T7_2620
  · exact T7_2621
theorem T5_148 : sieve roster 3 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,20}) (ds:=[0,1,2,4,8,16,20]) (mx:=20) (k:=16) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,12),(8,8,10),(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(16,2,18),(16,4,10),(16,4,11),(16,4,12),(16,4,13),(16,4,14),(16,4,15),(16,4,17),(16,4,18),(16,4,19),(16,8,24),(16,16,32),(20,1,21),(20,2,22),(20,4,24),(20,8,28),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_670
  · exact T6_671
  · exact T6_672
  · exact T6_673
  · exact T6_674
  · exact T6_675
  · exact T6_676
  · exact T6_677
  · exact T6_678
  · exact T6_679
  · exact T6_680
  · exact T6_681
  · exact T6_682
  · exact T6_683
  · exact T6_684
  · exact T6_685
  · exact T6_686
  · exact T6_687
  · exact T6_688
  · exact T6_689
  · exact T6_690
  · exact T6_691
  · exact T6_692
  · exact T6_693
  · exact T6_694
theorem row5_148 : sieve roster 3 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_148
end GP148
end MF25.ChapterSix.Table56
end
