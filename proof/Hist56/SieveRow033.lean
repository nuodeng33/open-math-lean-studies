module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow033.lean
section
namespace MF25.ChapterSix.Table56
namespace GP46
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5,10,20} 20 2 22 ≤ 5 := (cost_cut {0,1,2,4,5,10,20} 20 2 22 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(20,2,22),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,10,20}) (by decide +kernel) C0 F0
theorem T6_143 : sieve roster 2 [(20,2,22),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,5,10,20} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,5,10,20} 10 10 14).trans (by decide +kernel)
theorem C2 : cash [(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,5,10,20}) (by decide +kernel) C0 F1
theorem F2 : fee56 {0,1,2,4,5,10,14,20} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,5,10,14,20} 14 14 28).trans (by decide +kernel)
theorem C3 : cash [(14,14,28),(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,14,20}) (by decide +kernel) C2 F2
theorem T7_453 : sieve roster 1 [(14,14,28),(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,5,10,14,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,5,10,14,20} 20 10 30).trans (by decide +kernel)
theorem C4 : cash [(20,10,30),(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,14,20}) (by decide +kernel) C2 F3
theorem T7_454 : sieve roster 1 [(20,10,30),(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,4,5,10,20,30} 20 10 15 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 15).trans (by decide +kernel)
theorem C6 : cash [(20,10,15),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F4
theorem T7_468 : sieve roster 1 [(20,10,15),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,5,10,20,30} 20 10 16 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 16).trans (by decide +kernel)
theorem C7 : cash [(20,10,16),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F5
theorem T7_469 : sieve roster 1 [(20,10,16),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,5,10,20,30} 20 10 17 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 17).trans (by decide +kernel)
theorem C8 : cash [(20,10,17),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F6
theorem T7_470 : sieve roster 1 [(20,10,17),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,5,10,20,30} 20 10 18 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 18).trans (by decide +kernel)
theorem C9 : cash [(20,10,18),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F7
theorem T7_471 : sieve roster 1 [(20,10,18),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,5,10,20,30} 20 10 19 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 19).trans (by decide +kernel)
theorem C10 : cash [(20,10,19),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F8
theorem T7_472 : sieve roster 1 [(20,10,19),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,5,10,20,30} 20 10 21 ≤ 6 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 21).trans (by decide +kernel)
theorem C11 : cash [(20,10,21),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F9
theorem T7_473 : sieve roster 1 [(20,10,21),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,5,10,20,30} 20 10 22 ≤ 7 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 22).trans (by decide +kernel)
theorem C12 : cash [(20,10,22),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F10
theorem T7_474 : sieve roster 1 [(20,10,22),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,5,10,20,30} 20 10 23 ≤ 7 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 23).trans (by decide +kernel)
theorem C13 : cash [(20,10,23),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F11
theorem T7_475 : sieve roster 1 [(20,10,23),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,5,10,20,30} 20 10 24 ≤ 8 := (cost_forced {0,1,2,4,5,10,20,30} 20 10 24).trans (by decide +kernel)
theorem C14 : cash [(20,10,24),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,20,30}) (by decide +kernel) C5 F12
theorem T7_476 : sieve roster 1 [(20,10,24),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem B0 : gpK [(20,10,26),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 26 [(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_478 : sieve roster 1 [(20,10,26),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(20,10,27),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 27 [(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_479 : sieve roster 1 [(20,10,27),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(20,10,28),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 28 [(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_480 : sieve roster 1 [(20,10,28),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem B3 : gpK [(20,10,29),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 29 [(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_481 : sieve roster 1 [(20,10,29),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem C15 : cash [(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F13 : fee56 {0,1,2,4,5,10,20,40} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,5,10,20,40} 10 10 14).trans (by decide +kernel)
theorem C16 : cash [(10,10,14),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F13
theorem T7_487 : sieve roster 1 [(10,10,14),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem B4 : gpK [(10,10,16),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 16 [(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_489 : sieve roster 1 [(10,10,16),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem B5 : gpK [(10,10,17),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 17 [(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_490 : sieve roster 1 [(10,10,17),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem B6 : gpK [(10,10,18),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 18 [(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_491 : sieve roster 1 [(10,10,18),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem B7 : gpK [(10,10,19),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 19 [(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_492 : sieve roster 1 [(10,10,19),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B7
theorem F14 : fee56 {0,1,2,4,5,10,20,40} 20 20 14 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 14).trans (by decide +kernel)
theorem C17 : cash [(20,20,14),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F14
theorem T7_495 : sieve roster 1 [(20,20,14),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,5,10,20,40} 20 20 15 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 15).trans (by decide +kernel)
theorem C18 : cash [(20,20,15),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F15
theorem T7_496 : sieve roster 1 [(20,20,15),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,5,10,20,40} 20 20 16 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 16).trans (by decide +kernel)
theorem C19 : cash [(20,20,16),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F16
theorem T7_497 : sieve roster 1 [(20,20,16),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,5,10,20,40} 20 20 17 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 17).trans (by decide +kernel)
theorem C20 : cash [(20,20,17),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F17
theorem T7_498 : sieve roster 1 [(20,20,17),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,5,10,20,40} 20 20 18 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 18).trans (by decide +kernel)
theorem C21 : cash [(20,20,18),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F18
theorem T7_499 : sieve roster 1 [(20,20,18),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,5,10,20,40} 20 20 19 ≤ 5 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 19).trans (by decide +kernel)
theorem C22 : cash [(20,20,19),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F19
theorem T7_500 : sieve roster 1 [(20,20,19),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,5,10,20,40} 20 20 21 ≤ 6 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 21).trans (by decide +kernel)
theorem C23 : cash [(20,20,21),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F20
theorem T7_501 : sieve roster 1 [(20,20,21),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,5,10,20,40} 20 20 22 ≤ 7 := (cost_forced {0,1,2,4,5,10,20,40} 20 20 22).trans (by decide +kernel)
theorem C24 : cash [(20,20,22),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,20,40}) (by decide +kernel) C15 F21
theorem T7_502 : sieve roster 1 [(20,20,22),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem C25 : cash [(40,20,56),(40,20,60),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_71 : sieve roster 0 [(40,20,56),(40,20,60),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_budget C25 (by decide +kernel)
theorem T7_449 : sieve roster 1 [(20,20,40),(10,4,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,20,40}) (ds:=[0,1,2,4,5,10,14,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_450 : sieve roster 1 [(20,15,35),(10,5,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,35}) (ds:=[0,1,2,4,5,10,15,20,35]) (mx:=35) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_451 : sieve roster 1 [(20,20,40),(10,5,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,40}) (ds:=[0,1,2,4,5,10,15,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_452 : sieve roster 1 [(20,20,40),(10,10,12),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,12,20,40}) (ds:=[0,1,2,4,5,10,12,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_455 : sieve roster 1 [(20,14,34),(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,20,34}) (ds:=[0,1,2,4,5,10,14,20,34]) (mx:=34) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_456 : sieve roster 1 [(20,20,40),(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,20,40}) (ds:=[0,1,2,4,5,10,14,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_457 : sieve roster 1 [(15,15,30),(10,10,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,30}) (ds:=[0,1,2,4,5,10,15,20,30]) (mx:=30) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_458 : sieve roster 1 [(20,10,30),(10,10,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,30}) (ds:=[0,1,2,4,5,10,15,20,30]) (mx:=30) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_459 : sieve roster 1 [(20,15,35),(10,10,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,35}) (ds:=[0,1,2,4,5,10,15,20,35]) (mx:=35) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_460 : sieve roster 1 [(20,20,40),(10,10,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,40}) (ds:=[0,1,2,4,5,10,15,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_462 : sieve roster 1 [(24,20,44),(20,4,24),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,24,44}) (ds:=[0,1,2,4,5,10,20,24,44]) (mx:=44) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_463 : sieve roster 1 [(24,24,48),(20,4,24),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,24,48}) (ds:=[0,1,2,4,5,10,20,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_464 : sieve roster 1 [(20,20,40),(20,5,25),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25,40}) (ds:=[0,1,2,4,5,10,20,25,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_465 : sieve roster 1 [(25,10,35),(20,5,25),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25,35}) (ds:=[0,1,2,4,5,10,20,25,35]) (mx:=35) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_466 : sieve roster 1 [(25,20,45),(20,5,25),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25,45}) (ds:=[0,1,2,4,5,10,20,25,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_467 : sieve roster 1 [(25,25,50),(20,5,25),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25,50}) (ds:=[0,1,2,4,5,10,20,25,50]) (mx:=50) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_477 : sieve roster 1 [(20,10,25),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25,30}) (ds:=[0,1,2,4,5,10,20,25,30]) (mx:=30) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_482 : sieve roster 1 [(20,20,40),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30,40}) (ds:=[0,1,2,4,5,10,20,30,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_483 : sieve roster 1 [(30,5,35),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30,35}) (ds:=[0,1,2,4,5,10,20,30,35]) (mx:=35) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_484 : sieve roster 1 [(30,10,40),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30,40}) (ds:=[0,1,2,4,5,10,20,30,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_485 : sieve roster 1 [(30,20,50),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30,50}) (ds:=[0,1,2,4,5,10,20,30,50]) (mx:=50) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_486 : sieve roster 1 [(30,30,60),(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30,60}) (ds:=[0,1,2,4,5,10,20,30,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_488 : sieve roster 1 [(10,10,15),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,40}) (ds:=[0,1,2,4,5,10,15,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_493 : sieve roster 1 [(20,5,25),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25,40}) (ds:=[0,1,2,4,5,10,20,25,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_494 : sieve roster 1 [(20,10,30),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30,40}) (ds:=[0,1,2,4,5,10,20,30,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_503 : sieve roster 1 [(20,20,24),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,24,40}) (ds:=[0,1,2,4,5,10,20,24,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_504 : sieve roster 1 [(20,20,25),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25,40}) (ds:=[0,1,2,4,5,10,20,25,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_505 : sieve roster 1 [(20,20,30),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30,40}) (ds:=[0,1,2,4,5,10,20,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_506 : sieve roster 1 [(40,4,44),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,40,44}) (ds:=[0,1,2,4,5,10,20,40,44]) (mx:=44) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_507 : sieve roster 1 [(40,5,45),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,40,45}) (ds:=[0,1,2,4,5,10,20,40,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_508 : sieve roster 1 [(40,10,50),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,40,50}) (ds:=[0,1,2,4,5,10,20,40,50]) (mx:=50) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_509 : sieve roster 1 [(40,20,60),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,40,60}) (ds:=[0,1,2,4,5,10,20,40,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_71
theorem T7_510 : sieve roster 1 [(40,40,80),(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,40,80}) (ds:=[0,1,2,4,5,10,20,40,80]) (mx:=80) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_138 : sieve roster 2 [(10,4,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,20}) (ds:=[0,1,2,4,5,10,14,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_449
theorem T6_139 : sieve roster 2 [(10,5,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20}) (ds:=[0,1,2,4,5,10,15,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,15,35),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_450
  · exact T7_451
theorem T6_140 : sieve roster 2 [(10,10,12),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,12,20}) (ds:=[0,1,2,4,5,10,12,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_452
theorem T6_141 : sieve roster 2 [(10,10,14),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,20}) (ds:=[0,1,2,4,5,10,14,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(20,10,30),(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_453
  · exact T7_454
  · exact T7_455
  · exact T7_456
theorem T6_142 : sieve roster 2 [(10,10,15),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20}) (ds:=[0,1,2,4,5,10,15,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30),(20,10,30),(20,15,35),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_457
  · exact T7_458
  · exact T7_459
  · exact T7_460
theorem T6_144 : sieve roster 2 [(20,4,24),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,24}) (ds:=[0,1,2,4,5,10,20,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_462
  · exact T7_463
theorem T6_145 : sieve roster 2 [(20,5,25),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,25}) (ds:=[0,1,2,4,5,10,20,25]) (mx:=25) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(25,10,35),(25,20,45),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_464
  · exact T7_465
  · exact T7_466
  · exact T7_467
theorem T6_146 : sieve roster 2 [(20,10,30),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,30}) (ds:=[0,1,2,4,5,10,20,30]) (mx:=30) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,10,15),(20,10,16),(20,10,17),(20,10,18),(20,10,19),(20,10,21),(20,10,22),(20,10,23),(20,10,24),(20,10,25),(20,10,26),(20,10,27),(20,10,28),(20,10,29),(20,20,40),(30,5,35),(30,10,40),(30,20,50),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_468
  · exact T7_469
  · exact T7_470
  · exact T7_471
  · exact T7_472
  · exact T7_473
  · exact T7_474
  · exact T7_475
  · exact T7_476
  · exact T7_477
  · exact T7_478
  · exact T7_479
  · exact T7_480
  · exact T7_481
  · exact T7_482
  · exact T7_483
  · exact T7_484
  · exact T7_485
  · exact T7_486
theorem T6_147 : sieve roster 2 [(20,20,40),(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20,40}) (ds:=[0,1,2,4,5,10,20,40]) (mx:=40) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,14),(10,10,15),(10,10,16),(10,10,17),(10,10,18),(10,10,19),(20,5,25),(20,10,30),(20,20,14),(20,20,15),(20,20,16),(20,20,17),(20,20,18),(20,20,19),(20,20,21),(20,20,22),(20,20,24),(20,20,25),(20,20,30),(40,4,44),(40,5,45),(40,10,50),(40,20,60),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_487
  · exact T7_488
  · exact T7_489
  · exact T7_490
  · exact T7_491
  · exact T7_492
  · exact T7_493
  · exact T7_494
  · exact T7_495
  · exact T7_496
  · exact T7_497
  · exact T7_498
  · exact T7_499
  · exact T7_500
  · exact T7_501
  · exact T7_502
  · exact T7_503
  · exact T7_504
  · exact T7_505
  · exact T7_506
  · exact T7_507
  · exact T7_508
  · exact T7_509
  · exact T7_510
theorem T5_46 : sieve roster 3 [(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,20}) (ds:=[0,1,2,4,5,10,20]) (mx:=20) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,4,14),(10,5,15),(10,10,12),(10,10,14),(10,10,15),(20,2,22),(20,4,24),(20,5,25),(20,10,30),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_138
  · exact T6_139
  · exact T6_140
  · exact T6_141
  · exact T6_142
  · exact T6_143
  · exact T6_144
  · exact T6_145
  · exact T6_146
  · exact T6_147
theorem row5_46 : sieve roster 3 [(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := T5_46
end GP46
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP26
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,6,12,18} 6 6 11 ≤ 5 := (cost_cut {0,1,2,3,6,12,18} 6 6 11 9 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,6,11),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C0 F0
theorem T6_63 : sieve roster 2 [(6,6,11),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,3,6,12,18} 12 3 15 ≤ 5 := (cost_cut {0,1,2,3,6,12,18} 12 3 15 6 (by decide +kernel)).trans (by decide +kernel)
theorem C2 : cash [(12,3,15),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C0 F1
theorem T6_64 : sieve roster 2 [(12,3,15),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,3,6,12,18} 12 6 11 ≤ 4 := (cost_forced {0,1,2,3,6,12,18} 12 6 11).trans (by decide +kernel)
theorem C3 : cash [(12,6,11),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C0 F2
theorem T6_65 : sieve roster 2 [(12,6,11),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,3,6,12,18} 12 6 13 ≤ 5 := (cost_forced {0,1,2,3,6,12,18} 12 6 13).trans (by decide +kernel)
theorem C4 : cash [(12,6,13),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C0 F3
theorem T6_66 : sieve roster 2 [(12,6,13),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(3,3,6),(2,1,3),(1,1,2)] ≤ 2 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,3,6} 6 6 12 ≤ 5 := (cost_cut {0,1,2,3,6} 6 6 12 9 (by decide +kernel)).trans (by decide +kernel)
theorem C6 : cash [(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,3,6}) (by decide +kernel) C5 F4
theorem F5 : fee56 {0,1,2,3,6,12} 12 6 18 ≤ 7 := (cost_basic {0,1,2,3,6,12} 12 6 18).trans (by decide +kernel)
theorem C7 : cash [(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,3,6,12}) (by decide +kernel) C6 F5
theorem F6 : fee56 {0,1,2,3,6,12,18} 12 6 14 ≤ 6 := (cost_forced {0,1,2,3,6,12,18} 12 6 14).trans (by decide +kernel)
theorem C8 : cash [(12,6,14),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C7 F6
theorem T6_67 : sieve roster 2 [(12,6,14),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem B0 : gpK [(12,6,16),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 12 6 16 [(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T6_69 : sieve roster 2 [(12,6,16),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem B1 : gpK [(12,6,17),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 12 6 17 [(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T6_70 : sieve roster 2 [(12,6,17),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 2 B1
theorem F7 : fee56 {0,1,2,3,6,12,18} 18 2 20 ≤ 5 := (cost_cut {0,1,2,3,6,12,18} 18 2 20 3 (by decide +kernel)).trans (by decide +kernel)
theorem C9 : cash [(18,2,20),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C0 F7
theorem T6_72 : sieve roster 2 [(18,2,20),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,3,6,12,18} 18 3 21 ≤ 6 := (cost_cut {0,1,2,3,6,12,18} 18 3 21 6 (by decide +kernel)).trans (by decide +kernel)
theorem C10 : cash [(18,3,21),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C7 F8
theorem T6_73 : sieve roster 2 [(18,3,21),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,3,6,12,18} 12 6 15 ≤ 7 := (cost_basic {0,1,2,3,6,12,18} 12 6 15).trans (by decide +kernel)
theorem C11 : cash [(12,6,15),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C7 F9
theorem F10 : fee56 {0,1,2,3,6,12,15,18} 18 15 33 ≤ 11 := (cost_basic {0,1,2,3,6,12,15,18} 18 15 33).trans (by decide +kernel)
theorem C12 : cash [(18,15,33),(12,6,15),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,18}) (by decide +kernel) C11 F10
theorem T7_169 : sieve roster 1 [(18,15,33),(12,6,15),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,3,6,12,18} 12 12 24 ≤ 8 := (cost_basic {0,1,2,3,6,12,18} 12 12 24).trans (by decide +kernel)
theorem C13 : cash [(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C7 F11
theorem F12 : fee56 {0,1,2,3,6,12,18,24} 18 18 36 ≤ 10 := (cost_basic {0,1,2,3,6,12,18,24} 18 18 36).trans (by decide +kernel)
theorem C14 : cash [(18,18,36),(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C13 F12
theorem T7_175 : sieve roster 1 [(18,18,36),(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,3,6,12,18,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,3,6,12,18,24} 24 12 36).trans (by decide +kernel)
theorem C15 : cash [(24,12,36),(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C13 F13
theorem T7_176 : sieve roster 1 [(24,12,36),(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,3,6,12,18} 18 6 24 ≤ 8 := (cost_basic {0,1,2,3,6,12,18} 18 6 24).trans (by decide +kernel)
theorem C16 : cash [(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C7 F14
theorem C17 : cash [(18,18,36),(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C16 F12
theorem T7_182 : sieve roster 1 [(18,18,36),(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem C18 : cash [(24,12,36),(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C16 F13
theorem T7_183 : sieve roster 1 [(24,12,36),(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem C19 : cash [(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F15 : fee56 {0,1,2,3,6,12,18,30} 18 12 15 ≤ 5 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 15).trans (by decide +kernel)
theorem C20 : cash [(18,12,15),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F15
theorem T7_186 : sieve roster 1 [(18,12,15),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,3,6,12,18,30} 18 12 16 ≤ 5 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 16).trans (by decide +kernel)
theorem C21 : cash [(18,12,16),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F16
theorem T7_187 : sieve roster 1 [(18,12,16),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,3,6,12,18,30} 18 12 17 ≤ 5 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 17).trans (by decide +kernel)
theorem C22 : cash [(18,12,17),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F17
theorem T7_188 : sieve roster 1 [(18,12,17),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,3,6,12,18,30} 18 12 19 ≤ 6 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 19).trans (by decide +kernel)
theorem C23 : cash [(18,12,19),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F18
theorem T7_189 : sieve roster 1 [(18,12,19),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,3,6,12,18,30} 18 12 20 ≤ 7 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 20).trans (by decide +kernel)
theorem C24 : cash [(18,12,20),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F19
theorem T7_190 : sieve roster 1 [(18,12,20),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,3,6,12,18,30} 18 12 21 ≤ 8 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 21).trans (by decide +kernel)
theorem C25 : cash [(18,12,21),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F20
theorem T7_191 : sieve roster 1 [(18,12,21),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,3,6,12,18,30} 18 12 22 ≤ 8 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 22).trans (by decide +kernel)
theorem C26 : cash [(18,12,22),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F21
theorem T7_192 : sieve roster 1 [(18,12,22),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,3,6,12,18,30} 18 12 23 ≤ 8 := (cost_forced {0,1,2,3,6,12,18,30} 18 12 23).trans (by decide +kernel)
theorem C27 : cash [(18,12,23),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C19 F22
theorem T7_193 : sieve roster 1 [(18,12,23),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,3,6,12,18} 18 12 30 ≤ 9 := (cost_basic {0,1,2,3,6,12,18} 18 12 30).trans (by decide +kernel)
theorem C28 : cash [(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C7 F23
theorem F24 : fee56 {0,1,2,3,6,12,18,30} 18 12 24 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,30} 18 12 24).trans (by decide +kernel)
theorem C29 : cash [(18,12,24),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C28 F24
theorem T7_194 : sieve roster 1 [(18,12,24),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,3,6,12,18,30} 18 12 25 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,30} 18 12 25).trans (by decide +kernel)
theorem C30 : cash [(18,12,25),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C28 F25
theorem T7_195 : sieve roster 1 [(18,12,25),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,3,6,12,18,30} 18 12 26 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,30} 18 12 26).trans (by decide +kernel)
theorem C31 : cash [(18,12,26),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C28 F26
theorem T7_196 : sieve roster 1 [(18,12,26),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,3,6,12,18,30} 18 12 27 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,30} 18 12 27).trans (by decide +kernel)
theorem C32 : cash [(18,12,27),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C28 F27
theorem T7_197 : sieve roster 1 [(18,12,27),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,3,6,12,18,30} 18 12 28 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,30} 18 12 28).trans (by decide +kernel)
theorem C33 : cash [(18,12,28),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C28 F28
theorem T7_198 : sieve roster 1 [(18,12,28),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,3,6,12,18,30} 18 12 29 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,30} 18 12 29).trans (by decide +kernel)
theorem C34 : cash [(18,12,29),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C28 F29
theorem T7_199 : sieve roster 1 [(18,12,29),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,3,6,12,18,30} 30 6 36 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,30} 30 6 36).trans (by decide +kernel)
theorem C35 : cash [(30,6,36),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,30}) (by decide +kernel) C28 F30
theorem T7_201 : sieve roster 1 [(30,6,36),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,3,6,12,18} 18 18 36 ≤ 10 := (cost_basic {0,1,2,3,6,12,18} 18 18 36).trans (by decide +kernel)
theorem C36 : cash [(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,3,6,12,18}) (by decide +kernel) C7 F31
theorem F32 : fee56 {0,1,2,3,6,12,18,36} 12 12 24 ≤ 8 := (cost_basic {0,1,2,3,6,12,18,36} 12 12 24).trans (by decide +kernel)
theorem C37 : cash [(12,12,24),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C36 F32
theorem T7_205 : sieve roster 1 [(12,12,24),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,3,6,12,18,36} 18 6 24 ≤ 8 := (cost_basic {0,1,2,3,6,12,18,36} 18 6 24).trans (by decide +kernel)
theorem C38 : cash [(18,6,24),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C36 F33
theorem T7_206 : sieve roster 1 [(18,6,24),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem C39 : cash [(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F34 : fee56 {0,1,2,3,6,12,18,36} 18 18 14 ≤ 5 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 14).trans (by decide +kernel)
theorem C40 : cash [(18,18,14),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C39 F34
theorem T7_208 : sieve roster 1 [(18,18,14),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,3,6,12,18,36} 18 18 15 ≤ 5 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 15).trans (by decide +kernel)
theorem C41 : cash [(18,18,15),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C39 F35
theorem T7_209 : sieve roster 1 [(18,18,15),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,3,6,12,18,36} 18 18 16 ≤ 5 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 16).trans (by decide +kernel)
theorem C42 : cash [(18,18,16),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C39 F36
theorem T7_210 : sieve roster 1 [(18,18,16),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,3,6,12,18,36} 18 18 17 ≤ 5 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 17).trans (by decide +kernel)
theorem C43 : cash [(18,18,17),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C39 F37
theorem T7_211 : sieve roster 1 [(18,18,17),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,3,6,12,18,36} 18 18 19 ≤ 6 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 19).trans (by decide +kernel)
theorem C44 : cash [(18,18,19),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C39 F38
theorem T7_212 : sieve roster 1 [(18,18,19),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,3,6,12,18,36} 18 18 20 ≤ 7 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 20).trans (by decide +kernel)
theorem C45 : cash [(18,18,20),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C39 F39
theorem T7_213 : sieve roster 1 [(18,18,20),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,3,6,12,18,36} 18 18 21 ≤ 8 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 21).trans (by decide +kernel)
theorem C46 : cash [(18,18,21),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C36 F40
theorem T7_214 : sieve roster 1 [(18,18,21),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,3,6,12,18,36} 18 18 22 ≤ 8 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 22).trans (by decide +kernel)
theorem C47 : cash [(18,18,22),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C36 F41
theorem T7_215 : sieve roster 1 [(18,18,22),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,3,6,12,18,36} 18 18 23 ≤ 8 := (cost_forced {0,1,2,3,6,12,18,36} 18 18 23).trans (by decide +kernel)
theorem C48 : cash [(18,18,23),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C36 F42
theorem T7_216 : sieve roster 1 [(18,18,23),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,3,6,12,18,36} 36 3 39 ≤ 7 := (cost_cut {0,1,2,3,6,12,18,36} 36 3 39 6 (by decide +kernel)).trans (by decide +kernel)
theorem C49 : cash [(36,3,39),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,36}) (by decide +kernel) C39 F43
theorem T7_219 : sieve roster 1 [(36,3,39),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem T7_170 : sieve roster 1 [(18,18,36),(12,6,15),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,18,36}) (ds:=[0,1,2,3,6,12,15,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_177 : sieve roster 1 [(24,18,42),(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,42}) (ds:=[0,1,2,3,6,12,18,24,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_178 : sieve roster 1 [(24,24,48),(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,48}) (ds:=[0,1,2,3,6,12,18,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_184 : sieve roster 1 [(24,18,42),(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,42}) (ds:=[0,1,2,3,6,12,18,24,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_185 : sieve roster 1 [(24,24,48),(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,48}) (ds:=[0,1,2,3,6,12,18,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_200 : sieve roster 1 [(18,18,36),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,30,36}) (ds:=[0,1,2,3,6,12,18,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_202 : sieve roster 1 [(30,12,42),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,30,42}) (ds:=[0,1,2,3,6,12,18,30,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_203 : sieve roster 1 [(30,18,48),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,30,48}) (ds:=[0,1,2,3,6,12,18,30,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_204 : sieve roster 1 [(30,30,60),(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,30,60}) (ds:=[0,1,2,3,6,12,18,30,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_207 : sieve roster 1 [(18,12,30),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,30,36}) (ds:=[0,1,2,3,6,12,18,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_217 : sieve roster 1 [(18,18,24),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,36}) (ds:=[0,1,2,3,6,12,18,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_218 : sieve roster 1 [(18,18,30),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,30,36}) (ds:=[0,1,2,3,6,12,18,30,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_220 : sieve roster 1 [(36,6,42),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,36,42}) (ds:=[0,1,2,3,6,12,18,36,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_221 : sieve roster 1 [(36,12,48),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,36,48}) (ds:=[0,1,2,3,6,12,18,36,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_222 : sieve roster 1 [(36,18,54),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,36,54}) (ds:=[0,1,2,3,6,12,18,36,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_223 : sieve roster 1 [(36,36,72),(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,36,72}) (ds:=[0,1,2,3,6,12,18,36,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_68 : sieve roster 2 [(12,6,15),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,18}) (ds:=[0,1,2,3,6,12,15,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,15,33),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_169
  · exact T7_170
theorem T6_71 : sieve roster 2 [(12,12,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24}) (ds:=[0,1,2,3,6,12,18,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_175
  · exact T7_176
  · exact T7_177
  · exact T7_178
theorem T6_74 : sieve roster 2 [(18,6,24),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24}) (ds:=[0,1,2,3,6,12,18,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_182
  · exact T7_183
  · exact T7_184
  · exact T7_185
theorem T6_75 : sieve roster 2 [(18,12,30),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,30}) (ds:=[0,1,2,3,6,12,18,30]) (mx:=30) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,15),(18,12,16),(18,12,17),(18,12,19),(18,12,20),(18,12,21),(18,12,22),(18,12,23),(18,12,24),(18,12,25),(18,12,26),(18,12,27),(18,12,28),(18,12,29),(18,18,36),(30,6,36),(30,12,42),(30,18,48),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_186
  · exact T7_187
  · exact T7_188
  · exact T7_189
  · exact T7_190
  · exact T7_191
  · exact T7_192
  · exact T7_193
  · exact T7_194
  · exact T7_195
  · exact T7_196
  · exact T7_197
  · exact T7_198
  · exact T7_199
  · exact T7_200
  · exact T7_201
  · exact T7_202
  · exact T7_203
  · exact T7_204
theorem T6_76 : sieve roster 2 [(18,18,36),(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,36}) (ds:=[0,1,2,3,6,12,18,36]) (mx:=36) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(18,6,24),(18,12,30),(18,18,14),(18,18,15),(18,18,16),(18,18,17),(18,18,19),(18,18,20),(18,18,21),(18,18,22),(18,18,23),(18,18,24),(18,18,30),(36,3,39),(36,6,42),(36,12,48),(36,18,54),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_205
  · exact T7_206
  · exact T7_207
  · exact T7_208
  · exact T7_209
  · exact T7_210
  · exact T7_211
  · exact T7_212
  · exact T7_213
  · exact T7_214
  · exact T7_215
  · exact T7_216
  · exact T7_217
  · exact T7_218
  · exact T7_219
  · exact T7_220
  · exact T7_221
  · exact T7_222
  · exact T7_223
theorem T5_26 : sieve roster 3 [(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18}) (ds:=[0,1,2,3,6,12,18]) (mx:=18) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,11),(12,3,15),(12,6,11),(12,6,13),(12,6,14),(12,6,15),(12,6,16),(12,6,17),(12,12,24),(18,2,20),(18,3,21),(18,6,24),(18,12,30),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_63
  · exact T6_64
  · exact T6_65
  · exact T6_66
  · exact T6_67
  · exact T6_68
  · exact T6_69
  · exact T6_70
  · exact T6_71
  · exact T6_72
  · exact T6_73
  · exact T6_74
  · exact T6_75
  · exact T6_76
theorem row5_26 : sieve roster 3 [(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := T5_26
end GP26
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP147
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16,18} 8 8 11 ≤ 5 := (cost_forced {0,1,2,4,8,16,18} 8 8 11).trans (by decide +kernel)
theorem C1 : cash [(8,8,11),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C0 F0
theorem T6_657 : sieve roster 2 [(8,8,11),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,8,16} 16 2 18 ≤ 4 := (cost_cut {0,1,2,4,8,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C2 F1
theorem F2 : fee56 {0,1,2,4,8,16,18} 8 8 12 ≤ 6 := (cost_basic {0,1,2,4,8,16,18} 8 8 12).trans (by decide +kernel)
theorem C4 : cash [(8,8,12),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F2
theorem T6_658 : sieve roster 2 [(8,8,12),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,16,18} 8 8 13 ≤ 6 := (cost_basic {0,1,2,4,8,16,18} 8 8 13).trans (by decide +kernel)
theorem C5 : cash [(8,8,13),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F3
theorem T6_659 : sieve roster 2 [(8,8,13),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,16,18} 8 8 14 ≤ 6 := (cost_basic {0,1,2,4,8,16,18} 8 8 14).trans (by decide +kernel)
theorem C6 : cash [(8,8,14),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F4
theorem T6_660 : sieve roster 2 [(8,8,14),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,16,18} 8 8 15 ≤ 6 := (cost_basic {0,1,2,4,8,16,18} 8 8 15).trans (by decide +kernel)
theorem C7 : cash [(8,8,15),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F5
theorem T6_661 : sieve roster 2 [(8,8,15),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,16,18} 16 4 20 ≤ 6 := (cost_basic {0,1,2,4,8,16,18} 16 4 20).trans (by decide +kernel)
theorem C8 : cash [(16,4,20),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F6
theorem T6_662 : sieve roster 2 [(16,4,20),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,16,18} 18 2 20 ≤ 5 := (cost_cut {0,1,2,4,8,16,18} 18 2 20 4 (by decide +kernel)).trans (by decide +kernel)
theorem C9 : cash [(18,2,20),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C0 F7
theorem T6_665 : sieve roster 2 [(18,2,20),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,16,18} 16 8 24 ≤ 7 := (cost_basic {0,1,2,4,8,16,18} 16 8 24).trans (by decide +kernel)
theorem C10 : cash [(16,8,24),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F8
theorem F9 : fee56 {0,1,2,4,8,16,18,24} 24 18 42 ≤ 11 := (cost_basic {0,1,2,4,8,16,18,24} 24 18 42).trans (by decide +kernel)
theorem C11 : cash [(24,18,42),(16,8,24),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,24}) (by decide +kernel) C10 F9
theorem T7_2446 : sieve roster 1 [(24,18,42),(16,8,24),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,16,18} 16 16 32 ≤ 8 := (cost_basic {0,1,2,4,8,16,18} 16 16 32).trans (by decide +kernel)
theorem C12 : cash [(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F10
theorem F11 : fee56 {0,1,2,4,8,16,18,32} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,16,18,32} 18 18 36).trans (by decide +kernel)
theorem C13 : cash [(18,18,36),(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C12 F11
theorem T7_2448 : sieve roster 1 [(18,18,36),(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,16,18,32} 32 16 48 ≤ 10 := (cost_basic {0,1,2,4,8,16,18,32} 32 16 48).trans (by decide +kernel)
theorem C14 : cash [(32,16,48),(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,32}) (by decide +kernel) C12 F12
theorem T7_2449 : sieve roster 1 [(32,16,48),(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,16,18} 18 4 22 ≤ 7 := (cost_basic {0,1,2,4,8,16,18} 18 4 22).trans (by decide +kernel)
theorem C15 : cash [(18,4,22),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F13
theorem F14 : fee56 {0,1,2,4,8,16,18,22} 22 18 40 ≤ 11 := (cost_basic {0,1,2,4,8,16,18,22} 22 18 40).trans (by decide +kernel)
theorem C16 : cash [(22,18,40),(18,4,22),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,22}) (by decide +kernel) C15 F14
theorem T7_2453 : sieve roster 1 [(22,18,40),(18,4,22),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,16,18} 18 8 26 ≤ 8 := (cost_basic {0,1,2,4,8,16,18} 18 8 26).trans (by decide +kernel)
theorem C17 : cash [(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F15
theorem F16 : fee56 {0,1,2,4,8,16,18,26} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,16,18,26} 18 18 36).trans (by decide +kernel)
theorem C18 : cash [(18,18,36),(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,26}) (by decide +kernel) C17 F16
theorem T7_2455 : sieve roster 1 [(18,18,36),(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,16,18,26} 26 16 42 ≤ 10 := (cost_basic {0,1,2,4,8,16,18,26} 26 16 42).trans (by decide +kernel)
theorem C19 : cash [(26,16,42),(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,26}) (by decide +kernel) C17 F17
theorem T7_2456 : sieve roster 1 [(26,16,42),(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem C20 : cash [(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F18 : fee56 {0,1,2,4,8,16,18,34} 18 16 14 ≤ 2 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 14).trans (by decide +kernel)
theorem C21 : cash [(18,16,14),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F18
theorem T7_2459 : sieve roster 1 [(18,16,14),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,16,18,34} 18 16 15 ≤ 2 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 15).trans (by decide +kernel)
theorem C22 : cash [(18,16,15),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F19
theorem T7_2460 : sieve roster 1 [(18,16,15),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,16,18,34} 18 16 17 ≤ 3 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 17).trans (by decide +kernel)
theorem C23 : cash [(18,16,17),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 27 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F20
theorem T7_2461 : sieve roster 1 [(18,16,17),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,16,18,34} 18 16 19 ≤ 4 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 19).trans (by decide +kernel)
theorem C24 : cash [(18,16,19),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F21
theorem T7_2462 : sieve roster 1 [(18,16,19),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,16,18,34} 18 16 20 ≤ 5 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 20).trans (by decide +kernel)
theorem C25 : cash [(18,16,20),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F22
theorem T7_2463 : sieve roster 1 [(18,16,20),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,16,18,34} 18 16 21 ≤ 5 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 21).trans (by decide +kernel)
theorem C26 : cash [(18,16,21),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F23
theorem T7_2464 : sieve roster 1 [(18,16,21),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,16,18,34} 18 16 22 ≤ 6 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 22).trans (by decide +kernel)
theorem C27 : cash [(18,16,22),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F24
theorem T7_2465 : sieve roster 1 [(18,16,22),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,16,18,34} 18 16 23 ≤ 6 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 23).trans (by decide +kernel)
theorem C28 : cash [(18,16,23),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F25
theorem T7_2466 : sieve roster 1 [(18,16,23),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,16,18,34} 18 16 24 ≤ 7 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 24).trans (by decide +kernel)
theorem C29 : cash [(18,16,24),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F26
theorem T7_2467 : sieve roster 1 [(18,16,24),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,16,18,34} 18 16 25 ≤ 7 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 25).trans (by decide +kernel)
theorem C30 : cash [(18,16,25),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F27
theorem T7_2468 : sieve roster 1 [(18,16,25),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,16,18,34} 18 16 26 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 26).trans (by decide +kernel)
theorem C31 : cash [(18,16,26),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F28
theorem T7_2469 : sieve roster 1 [(18,16,26),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,16,18,34} 18 16 27 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 27).trans (by decide +kernel)
theorem C32 : cash [(18,16,27),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F29
theorem T7_2470 : sieve roster 1 [(18,16,27),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,16,18,34} 18 16 28 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 28).trans (by decide +kernel)
theorem C33 : cash [(18,16,28),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F30
theorem T7_2471 : sieve roster 1 [(18,16,28),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,8,16,18,34} 18 16 29 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 29).trans (by decide +kernel)
theorem C34 : cash [(18,16,29),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F31
theorem T7_2472 : sieve roster 1 [(18,16,29),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,16,18,34} 18 16 30 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 30).trans (by decide +kernel)
theorem C35 : cash [(18,16,30),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F32
theorem T7_2473 : sieve roster 1 [(18,16,30),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,16,18,34} 18 16 31 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,34} 18 16 31).trans (by decide +kernel)
theorem C36 : cash [(18,16,31),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C20 F33
theorem T7_2474 : sieve roster 1 [(18,16,31),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,16,18} 18 16 34 ≤ 9 := (cost_basic {0,1,2,4,8,16,18} 18 16 34).trans (by decide +kernel)
theorem C37 : cash [(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F34
theorem F35 : fee56 {0,1,2,4,8,16,18,34} 18 16 32 ≤ 9 := (cost_basic {0,1,2,4,8,16,18,34} 18 16 32).trans (by decide +kernel)
theorem C38 : cash [(18,16,32),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C37 F35
theorem T7_2475 : sieve roster 1 [(18,16,32),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,8,16,18,34} 18 16 33 ≤ 9 := (cost_basic {0,1,2,4,8,16,18,34} 18 16 33).trans (by decide +kernel)
theorem C39 : cash [(18,16,33),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C37 F36
theorem T7_2476 : sieve roster 1 [(18,16,33),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,16,18,34} 34 8 42 ≤ 9 := (cost_basic {0,1,2,4,8,16,18,34} 34 8 42).trans (by decide +kernel)
theorem C40 : cash [(34,8,42),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,34}) (by decide +kernel) C37 F37
theorem T7_2478 : sieve roster 1 [(34,8,42),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,8,16,18} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,16,18} 18 18 36).trans (by decide +kernel)
theorem C41 : cash [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,16,18}) (by decide +kernel) C3 F38
theorem F39 : fee56 {0,1,2,4,8,16,18,36} 16 16 32 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,36} 16 16 32).trans (by decide +kernel)
theorem C42 : cash [(16,16,32),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C41 F39
theorem T7_2482 : sieve roster 1 [(16,16,32),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,8,16,18,36} 18 8 26 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,36} 18 8 26).trans (by decide +kernel)
theorem C43 : cash [(18,8,26),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C41 F40
theorem T7_2483 : sieve roster 1 [(18,8,26),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem C44 : cash [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F41 : fee56 {0,1,2,4,8,16,18,36} 18 18 13 ≤ 5 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 13).trans (by decide +kernel)
theorem C45 : cash [(18,18,13),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C44 F41
theorem T7_2485 : sieve roster 1 [(18,18,13),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,4,8,16,18,36} 18 18 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 14).trans (by decide +kernel)
theorem C46 : cash [(18,18,14),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C44 F42
theorem T7_2486 : sieve roster 1 [(18,18,14),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,8,16,18,36} 18 18 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 15).trans (by decide +kernel)
theorem C47 : cash [(18,18,15),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C44 F43
theorem T7_2487 : sieve roster 1 [(18,18,15),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F44 : fee56 {0,1,2,4,8,16,18,36} 18 18 17 ≤ 5 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 17).trans (by decide +kernel)
theorem C48 : cash [(18,18,17),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C44 F44
theorem T7_2488 : sieve roster 1 [(18,18,17),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem F45 : fee56 {0,1,2,4,8,16,18,36} 18 18 19 ≤ 6 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 19).trans (by decide +kernel)
theorem C49 : cash [(18,18,19),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C44 F45
theorem T7_2489 : sieve roster 1 [(18,18,19),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,8,16,18,36} 18 18 20 ≤ 7 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 20).trans (by decide +kernel)
theorem C50 : cash [(18,18,20),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C44 F46
theorem T7_2490 : sieve roster 1 [(18,18,20),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,8,16,18,36} 18 18 21 ≤ 7 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 21).trans (by decide +kernel)
theorem C51 : cash [(18,18,21),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C44 F47
theorem T7_2491 : sieve roster 1 [(18,18,21),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,8,16,18,36} 18 18 22 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 22).trans (by decide +kernel)
theorem C52 : cash [(18,18,22),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C41 F48
theorem T7_2492 : sieve roster 1 [(18,18,22),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,8,16,18,36} 18 18 23 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 23).trans (by decide +kernel)
theorem C53 : cash [(18,18,23),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C41 F49
theorem T7_2493 : sieve roster 1 [(18,18,23),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,8,16,18,36} 18 18 24 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 24).trans (by decide +kernel)
theorem C54 : cash [(18,18,24),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C41 F50
theorem T7_2494 : sieve roster 1 [(18,18,24),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,8,16,18,36} 18 18 25 ≤ 8 := (cost_forced {0,1,2,4,8,16,18,36} 18 18 25).trans (by decide +kernel)
theorem C55 : cash [(18,18,25),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C41 F51
theorem T7_2495 : sieve roster 1 [(18,18,25),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem B0 : gpK [(18,18,27),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 18 18 27 [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2497 : sieve roster 1 [(18,18,27),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(18,18,28),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 18 18 28 [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2498 : sieve roster 1 [(18,18,28),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(18,18,29),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 18 18 29 [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2499 : sieve roster 1 [(18,18,29),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem B3 : gpK [(18,18,30),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 18 18 30 [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2500 : sieve roster 1 [(18,18,30),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem B4 : gpK [(18,18,31),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 18 18 31 [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2501 : sieve roster 1 [(18,18,31),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem F52 : fee56 {0,1,2,4,8,16,18,36} 36 4 40 ≤ 8 := (cost_basic {0,1,2,4,8,16,18,36} 36 4 40).trans (by decide +kernel)
theorem C56 : cash [(36,4,40),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,18,36}) (by decide +kernel) C41 F52
theorem T7_2504 : sieve roster 1 [(36,4,40),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem T7_2447 : sieve roster 1 [(24,24,48),(16,8,24),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24,48}) (ds:=[0,1,2,4,8,16,18,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2450 : sieve roster 1 [(32,18,50),(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,50}) (ds:=[0,1,2,4,8,16,18,32,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2451 : sieve roster 1 [(32,32,64),(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,64}) (ds:=[0,1,2,4,8,16,18,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2454 : sieve roster 1 [(22,22,44),(18,4,22),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,22,44}) (ds:=[0,1,2,4,8,16,18,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2457 : sieve roster 1 [(26,18,44),(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,26,44}) (ds:=[0,1,2,4,8,16,18,26,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2458 : sieve roster 1 [(26,26,52),(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,26,52}) (ds:=[0,1,2,4,8,16,18,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2477 : sieve roster 1 [(18,18,36),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,34,36}) (ds:=[0,1,2,4,8,16,18,34,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2479 : sieve roster 1 [(34,16,50),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,34,50}) (ds:=[0,1,2,4,8,16,18,34,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2480 : sieve roster 1 [(34,18,52),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,34,52}) (ds:=[0,1,2,4,8,16,18,34,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2481 : sieve roster 1 [(34,34,68),(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,34,68}) (ds:=[0,1,2,4,8,16,18,34,68]) (mx:=68) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2484 : sieve roster 1 [(18,16,34),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,34,36}) (ds:=[0,1,2,4,8,16,18,34,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2496 : sieve roster 1 [(18,18,26),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,26,36}) (ds:=[0,1,2,4,8,16,18,26,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2502 : sieve roster 1 [(18,18,32),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32,36}) (ds:=[0,1,2,4,8,16,18,32,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2503 : sieve roster 1 [(18,18,34),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,34,36}) (ds:=[0,1,2,4,8,16,18,34,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2505 : sieve roster 1 [(36,8,44),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,36,44}) (ds:=[0,1,2,4,8,16,18,36,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2506 : sieve roster 1 [(36,16,52),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,36,52}) (ds:=[0,1,2,4,8,16,18,36,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2507 : sieve roster 1 [(36,18,54),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,36,54}) (ds:=[0,1,2,4,8,16,18,36,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2508 : sieve roster 1 [(36,36,72),(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,36,72}) (ds:=[0,1,2,4,8,16,18,36,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_663 : sieve roster 2 [(16,8,24),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,24}) (ds:=[0,1,2,4,8,16,18,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2446
  · exact T7_2447
theorem T6_664 : sieve roster 2 [(16,16,32),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,32}) (ds:=[0,1,2,4,8,16,18,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(32,16,48),(32,18,50),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2448
  · exact T7_2449
  · exact T7_2450
  · exact T7_2451
theorem T6_666 : sieve roster 2 [(18,4,22),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,22}) (ds:=[0,1,2,4,8,16,18,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,18,40),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2453
  · exact T7_2454
theorem T6_667 : sieve roster 2 [(18,8,26),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,26}) (ds:=[0,1,2,4,8,16,18,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(26,16,42),(26,18,44),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2455
  · exact T7_2456
  · exact T7_2457
  · exact T7_2458
theorem T6_668 : sieve roster 2 [(18,16,34),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,34}) (ds:=[0,1,2,4,8,16,18,34]) (mx:=34) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,16,14),(18,16,15),(18,16,17),(18,16,19),(18,16,20),(18,16,21),(18,16,22),(18,16,23),(18,16,24),(18,16,25),(18,16,26),(18,16,27),(18,16,28),(18,16,29),(18,16,30),(18,16,31),(18,16,32),(18,16,33),(18,18,36),(34,8,42),(34,16,50),(34,18,52),(34,34,68)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2459
  · exact T7_2460
  · exact T7_2461
  · exact T7_2462
  · exact T7_2463
  · exact T7_2464
  · exact T7_2465
  · exact T7_2466
  · exact T7_2467
  · exact T7_2468
  · exact T7_2469
  · exact T7_2470
  · exact T7_2471
  · exact T7_2472
  · exact T7_2473
  · exact T7_2474
  · exact T7_2475
  · exact T7_2476
  · exact T7_2477
  · exact T7_2478
  · exact T7_2479
  · exact T7_2480
  · exact T7_2481
theorem T6_669 : sieve roster 2 [(18,18,36),(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18,36}) (ds:=[0,1,2,4,8,16,18,36]) (mx:=36) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(18,8,26),(18,16,34),(18,18,13),(18,18,14),(18,18,15),(18,18,17),(18,18,19),(18,18,20),(18,18,21),(18,18,22),(18,18,23),(18,18,24),(18,18,25),(18,18,26),(18,18,27),(18,18,28),(18,18,29),(18,18,30),(18,18,31),(18,18,32),(18,18,34),(36,4,40),(36,8,44),(36,16,52),(36,18,54),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2482
  · exact T7_2483
  · exact T7_2484
  · exact T7_2485
  · exact T7_2486
  · exact T7_2487
  · exact T7_2488
  · exact T7_2489
  · exact T7_2490
  · exact T7_2491
  · exact T7_2492
  · exact T7_2493
  · exact T7_2494
  · exact T7_2495
  · exact T7_2496
  · exact T7_2497
  · exact T7_2498
  · exact T7_2499
  · exact T7_2500
  · exact T7_2501
  · exact T7_2502
  · exact T7_2503
  · exact T7_2504
  · exact T7_2505
  · exact T7_2506
  · exact T7_2507
  · exact T7_2508
theorem T5_147 : sieve roster 3 [(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,18}) (ds:=[0,1,2,4,8,16,18]) (mx:=18) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,11),(8,8,12),(8,8,13),(8,8,14),(8,8,15),(16,4,20),(16,8,24),(16,16,32),(18,2,20),(18,4,22),(18,8,26),(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_657
  · exact T6_658
  · exact T6_659
  · exact T6_660
  · exact T6_661
  · exact T6_662
  · exact T6_663
  · exact T6_664
  · exact T6_665
  · exact T6_666
  · exact T6_667
  · exact T6_668
  · exact T6_669
theorem row5_147 : sieve roster 3 [(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_147
end GP147
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP77
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,12,16} 6 6 11 ≤ 5 := (cost_packed {0,1,2,4,6,12,16} 6 6 11 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,6,11),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C0 F0
theorem T6_261 : sieve roster 2 [(6,6,11),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,6,12,16} 12 4 11 ≤ 4 := (cost_forced {0,1,2,4,6,12,16} 12 4 11).trans (by decide +kernel)
theorem C2 : cash [(12,4,11),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 19 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C0 F1
theorem T6_262 : sieve roster 2 [(12,4,11),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,6,12,16} 12 4 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,16} 12 4 13).trans (by decide +kernel)
theorem C3 : cash [(12,4,13),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C0 F2
theorem T6_263 : sieve roster 2 [(12,4,13),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,6} 6 6 12 ≤ 5 := (cost_packed {0,1,2,4,6} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C4 F3
theorem F4 : fee56 {0,1,2,4,6,12} 12 4 16 ≤ 6 := (cost_basic {0,1,2,4,6,12} 12 4 16).trans (by decide +kernel)
theorem C6 : cash [(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C5 F4
theorem F5 : fee56 {0,1,2,4,6,12,16} 12 4 14 ≤ 6 := (cost_basic {0,1,2,4,6,12,16} 12 4 14).trans (by decide +kernel)
theorem C7 : cash [(12,4,14),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F5
theorem T6_264 : sieve roster 2 [(12,4,14),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,12,16} 12 4 15 ≤ 6 := (cost_basic {0,1,2,4,6,12,16} 12 4 15).trans (by decide +kernel)
theorem C8 : cash [(12,4,15),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F6
theorem T6_265 : sieve roster 2 [(12,4,15),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,12,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,6,12,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C9 : cash [(16,2,18),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C0 F7
theorem T6_268 : sieve roster 2 [(16,2,18),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,6,12,16} 12 6 18 ≤ 7 := (cost_basic {0,1,2,4,6,12,16} 12 6 18).trans (by decide +kernel)
theorem C10 : cash [(12,6,18),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F8
theorem F9 : fee56 {0,1,2,4,6,12,16,18} 18 16 34 ≤ 11 := (cost_basic {0,1,2,4,6,12,16,18} 18 16 34).trans (by decide +kernel)
theorem C11 : cash [(18,16,34),(12,6,18),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,18}) (by decide +kernel) C10 F9
theorem T7_853 : sieve roster 1 [(18,16,34),(12,6,18),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,6,12,16} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,16} 12 12 24).trans (by decide +kernel)
theorem C12 : cash [(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F10
theorem F11 : fee56 {0,1,2,4,6,12,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,24} 16 16 32).trans (by decide +kernel)
theorem C13 : cash [(16,16,32),(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C12 F11
theorem T7_855 : sieve roster 1 [(16,16,32),(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,6,12,16,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,24} 24 12 36).trans (by decide +kernel)
theorem C14 : cash [(24,12,36),(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C12 F12
theorem T7_856 : sieve roster 1 [(24,12,36),(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,6,12,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,6,12,16} 16 4 20).trans (by decide +kernel)
theorem C15 : cash [(16,4,20),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F13
theorem F14 : fee56 {0,1,2,4,6,12,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,6,12,16,20} 20 16 36).trans (by decide +kernel)
theorem C16 : cash [(20,16,36),(16,4,20),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,20}) (by decide +kernel) C15 F14
theorem T7_860 : sieve roster 1 [(20,16,36),(16,4,20),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,6,12,16} 16 6 22 ≤ 8 := (cost_basic {0,1,2,4,6,12,16} 16 6 22).trans (by decide +kernel)
theorem C17 : cash [(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F15
theorem F16 : fee56 {0,1,2,4,6,12,16,22} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,22} 16 16 32).trans (by decide +kernel)
theorem C18 : cash [(16,16,32),(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,22}) (by decide +kernel) C17 F16
theorem T7_862 : sieve roster 1 [(16,16,32),(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,12,16,22} 22 12 34 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,22} 22 12 34).trans (by decide +kernel)
theorem C19 : cash [(22,12,34),(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,22}) (by decide +kernel) C17 F17
theorem T7_863 : sieve roster 1 [(22,12,34),(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem C20 : cash [(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F18 : fee56 {0,1,2,4,6,12,16,28} 16 12 15 ≤ 4 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 15).trans (by decide +kernel)
theorem C21 : cash [(16,12,15),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F18
theorem T7_866 : sieve roster 1 [(16,12,15),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,6,12,16,28} 16 12 17 ≤ 5 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 17).trans (by decide +kernel)
theorem C22 : cash [(16,12,17),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F19
theorem T7_867 : sieve roster 1 [(16,12,17),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,6,12,16,28} 16 12 18 ≤ 6 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 18).trans (by decide +kernel)
theorem C23 : cash [(16,12,18),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F20
theorem T7_868 : sieve roster 1 [(16,12,18),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,6,12,16,28} 16 12 19 ≤ 6 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 19).trans (by decide +kernel)
theorem C24 : cash [(16,12,19),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F21
theorem T7_869 : sieve roster 1 [(16,12,19),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,6,12,16,28} 16 12 20 ≤ 7 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 20).trans (by decide +kernel)
theorem C25 : cash [(16,12,20),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F22
theorem T7_870 : sieve roster 1 [(16,12,20),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,6,12,16,28} 16 12 21 ≤ 7 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 21).trans (by decide +kernel)
theorem C26 : cash [(16,12,21),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F23
theorem T7_871 : sieve roster 1 [(16,12,21),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,6,12,16,28} 16 12 22 ≤ 8 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 22).trans (by decide +kernel)
theorem C27 : cash [(16,12,22),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F24
theorem T7_872 : sieve roster 1 [(16,12,22),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,6,12,16,28} 16 12 23 ≤ 8 := (cost_forced {0,1,2,4,6,12,16,28} 16 12 23).trans (by decide +kernel)
theorem C28 : cash [(16,12,23),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C20 F25
theorem T7_873 : sieve roster 1 [(16,12,23),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,6,12,16} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,6,12,16} 16 12 28).trans (by decide +kernel)
theorem C29 : cash [(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F26
theorem F27 : fee56 {0,1,2,4,6,12,16,28} 16 12 24 ≤ 9 := (cost_basic {0,1,2,4,6,12,16,28} 16 12 24).trans (by decide +kernel)
theorem C30 : cash [(16,12,24),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C29 F27
theorem T7_874 : sieve roster 1 [(16,12,24),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,6,12,16,28} 16 12 25 ≤ 9 := (cost_basic {0,1,2,4,6,12,16,28} 16 12 25).trans (by decide +kernel)
theorem C31 : cash [(16,12,25),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C29 F28
theorem T7_875 : sieve roster 1 [(16,12,25),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,6,12,16,28} 16 12 26 ≤ 9 := (cost_basic {0,1,2,4,6,12,16,28} 16 12 26).trans (by decide +kernel)
theorem C32 : cash [(16,12,26),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C29 F29
theorem T7_876 : sieve roster 1 [(16,12,26),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,6,12,16,28} 16 12 27 ≤ 9 := (cost_basic {0,1,2,4,6,12,16,28} 16 12 27).trans (by decide +kernel)
theorem C33 : cash [(16,12,27),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C29 F30
theorem T7_877 : sieve roster 1 [(16,12,27),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,6,12,16,28} 28 6 34 ≤ 9 := (cost_basic {0,1,2,4,6,12,16,28} 28 6 34).trans (by decide +kernel)
theorem C34 : cash [(28,6,34),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,28}) (by decide +kernel) C29 F31
theorem T7_879 : sieve roster 1 [(28,6,34),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,6,12,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,12,16} 16 16 32).trans (by decide +kernel)
theorem C35 : cash [(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,6,12,16}) (by decide +kernel) C6 F32
theorem F33 : fee56 {0,1,2,4,6,12,16,32} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,16,32} 12 12 24).trans (by decide +kernel)
theorem C36 : cash [(12,12,24),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C35 F33
theorem T7_883 : sieve roster 1 [(12,12,24),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,6,12,16,32} 16 6 22 ≤ 8 := (cost_basic {0,1,2,4,6,12,16,32} 16 6 22).trans (by decide +kernel)
theorem C37 : cash [(16,6,22),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C35 F34
theorem T7_884 : sieve roster 1 [(16,6,22),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem C38 : cash [(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F35 : fee56 {0,1,2,4,6,12,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 14).trans (by decide +kernel)
theorem C39 : cash [(16,16,14),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C38 F35
theorem T7_886 : sieve roster 1 [(16,16,14),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,6,12,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 15).trans (by decide +kernel)
theorem C40 : cash [(16,16,15),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C38 F36
theorem T7_887 : sieve roster 1 [(16,16,15),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,6,12,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 17).trans (by decide +kernel)
theorem C41 : cash [(16,16,17),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C38 F37
theorem T7_888 : sieve roster 1 [(16,16,17),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,6,12,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 18).trans (by decide +kernel)
theorem C42 : cash [(16,16,18),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C38 F38
theorem T7_889 : sieve roster 1 [(16,16,18),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,6,12,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 19).trans (by decide +kernel)
theorem C43 : cash [(16,16,19),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C38 F39
theorem T7_890 : sieve roster 1 [(16,16,19),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,6,12,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 20).trans (by decide +kernel)
theorem C44 : cash [(16,16,20),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C35 F40
theorem T7_891 : sieve roster 1 [(16,16,20),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,6,12,16,32} 16 16 21 ≤ 8 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 21).trans (by decide +kernel)
theorem C45 : cash [(16,16,21),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C35 F41
theorem T7_892 : sieve roster 1 [(16,16,21),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem B0 : gpK [(16,16,23),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 16 16 23 [(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_894 : sieve roster 1 [(16,16,23),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem F42 : fee56 {0,1,2,4,6,12,16,32} 32 4 36 ≤ 8 := (cost_basic {0,1,2,4,6,12,16,32} 32 4 36).trans (by decide +kernel)
theorem C46 : cash [(32,4,36),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C35 F42
theorem T7_897 : sieve roster 1 [(32,4,36),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem L8_214 : sieve roster 0 [(28,28,56),(28,16,44),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_215 : sieve roster 0 [(28,16,44),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_216 : sieve roster 0 [(28,28,18),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_217 : sieve roster 0 [(28,28,19),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_218 : sieve roster 0 [(28,28,20),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_219 : sieve roster 0 [(28,28,21),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_220 : sieve roster 0 [(28,28,22),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_221 : sieve roster 0 [(28,28,23),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_222 : sieve roster 0 [(28,28,24),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_223 : sieve roster 0 [(28,28,25),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_224 : sieve roster 0 [(28,28,26),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_225 : sieve roster 0 [(28,28,27),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_226 : sieve roster 0 [(28,28,29),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_227 : sieve roster 0 [(28,28,30),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_228 : sieve roster 0 [(28,28,31),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_229 : sieve roster 0 [(28,28,32),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_230 : sieve roster 0 [(28,28,34),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_231 : sieve roster 0 [(28,28,40),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_232 : sieve roster 0 [(28,28,44),(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F43 : fee56 {0,1,2,4,6,12,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,6,12,16,32} 16 16 24).trans (by decide +kernel)
theorem C47 : cash [(16,16,24),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C35 F43
theorem F44 : fee56 {0,1,2,4,6,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,6,12,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C48 : cash [(32,24,56),(16,16,24),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,16,24,32}) (by decide +kernel) C47 F44
theorem L8_233 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C48 (by decide +kernel)
theorem F45 : fee56 {0,1,2,4,6,12,16,32} 16 16 28 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,32} 16 16 28).trans (by decide +kernel)
theorem C49 : cash [(16,16,28),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,16,32}) (by decide +kernel) C35 F45
theorem F46 : fee56 {0,1,2,4,6,12,16,28,32} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,16,28,32} 28 28 56).trans (by decide +kernel)
theorem C50 : cash [(28,28,56),(16,16,28),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,16,28,32}) (by decide +kernel) C49 F46
theorem L8_234 : sieve roster 0 [(28,28,56),(16,16,28),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C50 (by decide +kernel)
theorem T7_854 : sieve roster 1 [(18,18,36),(12,6,18),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,18,36}) (ds:=[0,1,2,4,6,12,16,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_857 : sieve roster 1 [(24,16,40),(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,40}) (ds:=[0,1,2,4,6,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_858 : sieve roster 1 [(24,24,48),(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,48}) (ds:=[0,1,2,4,6,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_861 : sieve roster 1 [(20,20,40),(16,4,20),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,20,40}) (ds:=[0,1,2,4,6,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_864 : sieve roster 1 [(22,16,38),(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,22,38}) (ds:=[0,1,2,4,6,12,16,22,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_865 : sieve roster 1 [(22,22,44),(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,22,44}) (ds:=[0,1,2,4,6,12,16,22,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_878 : sieve roster 1 [(16,16,32),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,28,32}) (ds:=[0,1,2,4,6,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_880 : sieve roster 1 [(28,12,40),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,28,40}) (ds:=[0,1,2,4,6,12,16,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_881 : sieve roster 1 [(28,16,44),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,28,44}) (ds:=[0,1,2,4,6,12,16,28,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_214
theorem T7_882 : sieve roster 1 [(28,28,56),(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,28,56}) (ds:=[0,1,2,4,6,12,16,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,16,44),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,34),(28,28,40),(28,28,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_215
  · exact L8_216
  · exact L8_217
  · exact L8_218
  · exact L8_219
  · exact L8_220
  · exact L8_221
  · exact L8_222
  · exact L8_223
  · exact L8_224
  · exact L8_225
  · exact L8_226
  · exact L8_227
  · exact L8_228
  · exact L8_229
  · exact L8_230
  · exact L8_231
  · exact L8_232
theorem T7_885 : sieve roster 1 [(16,12,28),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,28,32}) (ds:=[0,1,2,4,6,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_893 : sieve roster 1 [(16,16,22),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,22,32}) (ds:=[0,1,2,4,6,12,16,22,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_895 : sieve roster 1 [(16,16,24),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,32}) (ds:=[0,1,2,4,6,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_233
theorem T7_896 : sieve roster 1 [(16,16,28),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,28,32}) (ds:=[0,1,2,4,6,12,16,28,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_234
theorem T7_898 : sieve roster 1 [(32,6,38),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,32,38}) (ds:=[0,1,2,4,6,12,16,32,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_899 : sieve roster 1 [(32,12,44),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,32,44}) (ds:=[0,1,2,4,6,12,16,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_900 : sieve roster 1 [(32,16,48),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,32,48}) (ds:=[0,1,2,4,6,12,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_901 : sieve roster 1 [(32,32,64),(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,32,64}) (ds:=[0,1,2,4,6,12,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_266 : sieve roster 2 [(12,6,18),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,18}) (ds:=[0,1,2,4,6,12,16,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_853
  · exact T7_854
theorem T6_267 : sieve roster 2 [(12,12,24),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24}) (ds:=[0,1,2,4,6,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_855
  · exact T7_856
  · exact T7_857
  · exact T7_858
theorem T6_269 : sieve roster 2 [(16,4,20),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,20}) (ds:=[0,1,2,4,6,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_860
  · exact T7_861
theorem T6_270 : sieve roster 2 [(16,6,22),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,22}) (ds:=[0,1,2,4,6,12,16,22]) (mx:=22) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(22,12,34),(22,16,38),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_862
  · exact T7_863
  · exact T7_864
  · exact T7_865
theorem T6_271 : sieve roster 2 [(16,12,28),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,28}) (ds:=[0,1,2,4,6,12,16,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,15),(16,12,17),(16,12,18),(16,12,19),(16,12,20),(16,12,21),(16,12,22),(16,12,23),(16,12,24),(16,12,25),(16,12,26),(16,12,27),(16,16,32),(28,6,34),(28,12,40),(28,16,44),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_866
  · exact T7_867
  · exact T7_868
  · exact T7_869
  · exact T7_870
  · exact T7_871
  · exact T7_872
  · exact T7_873
  · exact T7_874
  · exact T7_875
  · exact T7_876
  · exact T7_877
  · exact T7_878
  · exact T7_879
  · exact T7_880
  · exact T7_881
  · exact T7_882
theorem T6_272 : sieve roster 2 [(16,16,32),(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,32}) (ds:=[0,1,2,4,6,12,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(16,6,22),(16,12,28),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,4,36),(32,6,38),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_883
  · exact T7_884
  · exact T7_885
  · exact T7_886
  · exact T7_887
  · exact T7_888
  · exact T7_889
  · exact T7_890
  · exact T7_891
  · exact T7_892
  · exact T7_893
  · exact T7_894
  · exact T7_895
  · exact T7_896
  · exact T7_897
  · exact T7_898
  · exact T7_899
  · exact T7_900
  · exact T7_901
theorem T5_77 : sieve roster 3 [(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16}) (ds:=[0,1,2,4,6,12,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,11),(12,4,11),(12,4,13),(12,4,14),(12,4,15),(12,6,18),(12,12,24),(16,2,18),(16,4,20),(16,6,22),(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_261
  · exact T6_262
  · exact T6_263
  · exact T6_264
  · exact T6_265
  · exact T6_266
  · exact T6_267
  · exact T6_268
  · exact T6_269
  · exact T6_270
  · exact T6_271
  · exact T6_272
theorem row5_77 : sieve roster 3 [(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_77
end GP77
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_46 : sieve roster 3 [(10,10,20),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := GP46.row5_46
theorem row5_26 : sieve roster 3 [(12,6,18),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := GP26.row5_26
theorem row5_147 : sieve roster 3 [(16,2,18),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP147.row5_147
theorem row5_77 : sieve roster 3 [(12,4,16),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP77.row5_77
#print axioms row5_77
end MF25.ChapterSix.Table56
end
