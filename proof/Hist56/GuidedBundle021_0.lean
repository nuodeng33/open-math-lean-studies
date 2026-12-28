module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- GuidedBundle021_0.lean
section
namespace MF25.ChapterSix.Table56
namespace GP112
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 8 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,10} 10 2 12 ≤ 4 := (cost_cut {0,1,2,4,8,10} 10 2 12 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 10 10 20).trans (by decide +kernel)
theorem C2 : cash [(10,10,20),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F1
theorem T6_413 : sieve roster 2 [(10,10,20),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,10,12} 12 8 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 12 8 20).trans (by decide +kernel)
theorem C3 : cash [(12,8,20),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F2
theorem T6_414 : sieve roster 2 [(12,8,20),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C4 F3
theorem C6 : cash [(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C5 F0
theorem F4 : fee56 {0,1,2,4,8,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,8,10,12} 12 10 22).trans (by decide +kernel)
theorem C7 : cash [(12,10,22),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C6 F4
theorem T6_415 : sieve roster 2 [(12,10,22),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,8,10,12} 12 12 24).trans (by decide +kernel)
theorem C8 : cash [(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,10,12,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,8,10,12,24} 24 10 34).trans (by decide +kernel)
theorem C9 : cash [(24,10,34),(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,24}) (by decide +kernel) C8 F6
theorem T7_1439 : sieve roster 1 [(24,10,34),(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem C10 : cash [(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C6 F5
theorem F7 : fee56 {0,1,2,4,8,10,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,8,10,12,24} 24 12 36).trans (by decide +kernel)
theorem C11 : cash [(24,12,36),(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,24}) (by decide +kernel) C10 F7
theorem T7_1440 : sieve roster 1 [(24,12,36),(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem T7_1441 : sieve roster 1 [(24,24,48),(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,48}) (ds:=[0,1,2,4,8,10,12,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_416 : sieve roster 2 [(12,12,24),(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24}) (ds:=[0,1,2,4,8,10,12,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1439
  · exact T7_1440
  · exact T7_1441
theorem T5_112 : sieve roster 3 [(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12}) (ds:=[0,1,2,4,8,10,12]) (mx:=12) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(12,8,20),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_413
  · exact T6_414
  · exact T6_415
  · exact T6_416
theorem row5_112 : sieve roster 3 [(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_112
end GP112
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP120
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8,12} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 10 10 20).trans (by decide +kernel)
theorem C2 : cash [(10,10,20),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F1
theorem T6_461 : sieve roster 2 [(10,10,20),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,10,12} 12 8 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 12 8 20).trans (by decide +kernel)
theorem C3 : cash [(12,8,20),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F2
theorem T6_462 : sieve roster 2 [(12,8,20),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,8,10,12} 12 10 22).trans (by decide +kernel)
theorem C4 : cash [(12,10,22),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,10,12,22} 22 12 34 ≤ 11 := (cost_basic {0,1,2,4,8,10,12,22} 22 12 34).trans (by decide +kernel)
theorem C5 : cash [(22,12,34),(12,10,22),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,22}) (by decide +kernel) C4 F4
theorem T7_1639 : sieve roster 1 [(22,12,34),(12,10,22),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,8,10,12} 12 12 24).trans (by decide +kernel)
theorem C6 : cash [(12,12,24),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,10,12,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,8,10,12,24} 24 10 34).trans (by decide +kernel)
theorem C7 : cash [(24,10,34),(12,12,24),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,24}) (by decide +kernel) C6 F6
theorem T7_1641 : sieve roster 1 [(24,10,34),(12,12,24),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem T7_1640 : sieve roster 1 [(22,22,44),(12,10,22),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,22,44}) (ds:=[0,1,2,4,8,10,12,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1642 : sieve roster 1 [(24,12,36),(12,12,24),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,36}) (ds:=[0,1,2,4,8,10,12,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1643 : sieve roster 1 [(24,24,48),(12,12,24),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,48}) (ds:=[0,1,2,4,8,10,12,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_463 : sieve roster 2 [(12,10,22),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,22}) (ds:=[0,1,2,4,8,10,12,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,12,34),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1639
  · exact T7_1640
theorem T6_464 : sieve roster 2 [(12,12,24),(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24}) (ds:=[0,1,2,4,8,10,12,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1641
  · exact T7_1642
  · exact T7_1643
theorem T5_120 : sieve roster 3 [(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12}) (ds:=[0,1,2,4,8,10,12]) (mx:=12) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(12,8,20),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_461
  · exact T6_462
  · exact T6_463
  · exact T6_464
theorem row5_120 : sieve roster 3 [(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_120
end GP120
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP123
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12} 8 4 9 ≤ 3 := (cost_packed {0,1,2,4,8,12} 8 4 9 0 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,9,12} 9 9 18 ≤ 8 := (cost_basic {0,1,2,4,8,9,12} 9 9 18).trans (by decide +kernel)
theorem C2 : cash [(9,9,18),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,12}) (by decide +kernel) C1 F1
theorem T6_468 : sieve roster 2 [(9,9,18),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,9,12} 12 8 20 ≤ 8 := (cost_basic {0,1,2,4,8,9,12} 12 8 20).trans (by decide +kernel)
theorem C3 : cash [(12,8,20),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,12}) (by decide +kernel) C1 F2
theorem T6_469 : sieve roster 2 [(12,8,20),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,9,12} 12 9 21 ≤ 9 := (cost_basic {0,1,2,4,8,9,12} 12 9 21).trans (by decide +kernel)
theorem C4 : cash [(12,9,21),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,12}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,9,12,21} 21 12 33 ≤ 11 := (cost_basic {0,1,2,4,8,9,12,21} 21 12 33).trans (by decide +kernel)
theorem C5 : cash [(21,12,33),(12,9,21),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,12,21}) (by decide +kernel) C4 F4
theorem T7_1650 : sieve roster 1 [(21,12,33),(12,9,21),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,9,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,8,9,12} 12 12 24).trans (by decide +kernel)
theorem C6 : cash [(12,12,24),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,12}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,9,12,24} 24 9 33 ≤ 10 := (cost_basic {0,1,2,4,8,9,12,24} 24 9 33).trans (by decide +kernel)
theorem C7 : cash [(24,9,33),(12,12,24),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,12,24}) (by decide +kernel) C6 F6
theorem T7_1652 : sieve roster 1 [(24,9,33),(12,12,24),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem T7_1651 : sieve roster 1 [(21,21,42),(12,9,21),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,21,42}) (ds:=[0,1,2,4,8,9,12,21,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1653 : sieve roster 1 [(24,12,36),(12,12,24),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24,36}) (ds:=[0,1,2,4,8,9,12,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1654 : sieve roster 1 [(24,24,48),(12,12,24),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24,48}) (ds:=[0,1,2,4,8,9,12,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_470 : sieve roster 2 [(12,9,21),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,21}) (ds:=[0,1,2,4,8,9,12,21]) (mx:=21) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(21,12,33),(21,21,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1650
  · exact T7_1651
theorem T6_471 : sieve roster 2 [(12,12,24),(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24}) (ds:=[0,1,2,4,8,9,12,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,9,33),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1652
  · exact T7_1653
  · exact T7_1654
theorem T5_123 : sieve roster 3 [(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12}) (ds:=[0,1,2,4,8,9,12]) (mx:=12) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,9,18),(12,8,20),(12,9,21),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_468
  · exact T6_469
  · exact T6_470
  · exact T6_471
theorem row5_123 : sieve roster 3 [(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_123
end GP123
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP127
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12} 12 1 13 ≤ 3 := (cost_cut {0,1,2,4,8,12} 12 1 13 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,12,13} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,13} 12 12 24).trans (by decide +kernel)
theorem C2 : cash [(12,12,24),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,13}) (by decide +kernel) C1 F1
theorem T6_499 : sieve roster 2 [(12,12,24),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,13} 13 8 21 ≤ 8 := (cost_basic {0,1,2,4,8,12,13} 13 8 21).trans (by decide +kernel)
theorem C3 : cash [(13,8,21),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,13}) (by decide +kernel) C1 F2
theorem T6_500 : sieve roster 2 [(13,8,21),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,12,13} 13 12 25 ≤ 9 := (cost_basic {0,1,2,4,8,12,13} 13 12 25).trans (by decide +kernel)
theorem C4 : cash [(13,12,25),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,13}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,12,13,25} 25 13 38 ≤ 11 := (cost_basic {0,1,2,4,8,12,13,25} 25 13 38).trans (by decide +kernel)
theorem C5 : cash [(25,13,38),(13,12,25),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,13,25}) (by decide +kernel) C4 F4
theorem T7_1740 : sieve roster 1 [(25,13,38),(13,12,25),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,12,13} 13 13 26 ≤ 10 := (cost_basic {0,1,2,4,8,12,13} 13 13 26).trans (by decide +kernel)
theorem C6 : cash [(13,13,26),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,13}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,12,13,26} 26 12 38 ≤ 10 := (cost_basic {0,1,2,4,8,12,13,26} 26 12 38).trans (by decide +kernel)
theorem C7 : cash [(26,12,38),(13,13,26),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,13,26}) (by decide +kernel) C6 F6
theorem T7_1742 : sieve roster 1 [(26,12,38),(13,13,26),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem T7_1741 : sieve roster 1 [(25,25,50),(13,12,25),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,25,50}) (ds:=[0,1,2,4,8,12,13,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1743 : sieve roster 1 [(26,13,39),(13,13,26),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,26,39}) (ds:=[0,1,2,4,8,12,13,26,39]) (mx:=39) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1744 : sieve roster 1 [(26,26,52),(13,13,26),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,26,52}) (ds:=[0,1,2,4,8,12,13,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_501 : sieve roster 2 [(13,12,25),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,25}) (ds:=[0,1,2,4,8,12,13,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,13,38),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1740
  · exact T7_1741
theorem T6_502 : sieve roster 2 [(13,13,26),(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,26}) (ds:=[0,1,2,4,8,12,13,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(26,12,38),(26,13,39),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1742
  · exact T7_1743
  · exact T7_1744
theorem T5_127 : sieve roster 3 [(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13}) (ds:=[0,1,2,4,8,12,13]) (mx:=13) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(13,8,21),(13,12,25),(13,13,26)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_499
  · exact T6_500
  · exact T6_501
  · exact T6_502
theorem row5_127 : sieve roster 3 [(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_127
end GP127
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP34
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,1,5),(2,2,4),(1,1,2)] ≤ 2 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5} 4 4 8 ≤ 2 := (cost_cut {0,1,2,4,5} 4 4 8 6 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 4 := tab_cons (D:={0,1,2,4,5}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,5,8} 8 8 16 ≤ 8 := (cost_basic {0,1,2,4,5,8} 8 8 16).trans (by decide +kernel)
theorem C2 : cash [(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,5,8}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,5,8,16} 16 5 21 ≤ 8 := (cost_basic {0,1,2,4,5,8,16} 16 5 21).trans (by decide +kernel)
theorem C3 : cash [(16,5,21),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C2 F2
theorem T6_103 : sieve roster 2 [(16,5,21),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,5,8} 8 8 16 ≤ 7 := (cost_packed {0,1,2,4,5,8} 8 8 16 10 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,5,8}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,5,8,16} 16 8 24 ≤ 9 := (cost_basic {0,1,2,4,5,8,16} 16 8 24).trans (by decide +kernel)
theorem C5 : cash [(16,8,24),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C4 F4
theorem T6_104 : sieve roster 2 [(16,8,24),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem C6 : cash [(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F5 : fee56 {0,1,2,4,5,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C7 : cash [(16,16,17),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C6 F5
theorem T7_359 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,5,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C8 : cash [(16,16,18),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C6 F6
theorem T7_360 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,5,8,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 20).trans (by decide +kernel)
theorem C9 : cash [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C6 F7
theorem T7_361 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,5,8,16,32} 16 16 21 ≤ 9 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 21).trans (by decide +kernel)
theorem C10 : cash [(16,16,21),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C6 F8
theorem T7_362 : sieve roster 1 [(16,16,21),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,5,8,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,5,8,16} 16 16 32).trans (by decide +kernel)
theorem C11 : cash [(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C2 F9
theorem F10 : fee56 {0,1,2,4,5,8,16,32} 16 16 24 ≤ 10 := (cost_basic {0,1,2,4,5,8,16,32} 16 16 24).trans (by decide +kernel)
theorem C12 : cash [(16,16,24),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C11 F10
theorem T7_363 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,5,8,16,32} 32 8 40 ≤ 10 := (cost_basic {0,1,2,4,5,8,16,32} 32 8 40).trans (by decide +kernel)
theorem C13 : cash [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C11 F11
theorem T7_364 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem C14 : cash [(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C4 F9
theorem F12 : fee56 {0,1,2,4,5,8,16,32} 32 16 48 ≤ 11 := (cost_basic {0,1,2,4,5,8,16,32} 32 16 48).trans (by decide +kernel)
theorem C15 : cash [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C14 F12
theorem T7_365 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem T7_366 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32,64}) (ds:=[0,1,2,4,5,8,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_105 : sieve roster 2 [(16,16,32),(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32}) (ds:=[0,1,2,4,5,8,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,20),(16,16,21),(16,16,24),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_359
  · exact T7_360
  · exact T7_361
  · exact T7_362
  · exact T7_363
  · exact T7_364
  · exact T7_365
  · exact T7_366
theorem T5_34 : sieve roster 3 [(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16}) (ds:=[0,1,2,4,5,8,16]) (mx:=16) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,5,21),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T6_103
  · exact T6_104
  · exact T6_105
theorem row5_34 : sieve roster 3 [(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := T5_34
end GP34
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP84
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 5 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5,8} 8 8 16 ≤ 7 := (cost_packed {0,1,2,4,5,8} 8 8 16 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,5,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,5,8,16} 16 5 21 ≤ 8 := (cost_basic {0,1,2,4,5,8,16} 16 5 21).trans (by decide +kernel)
theorem C2 : cash [(16,5,21),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C1 F1
theorem T6_320 : sieve roster 2 [(16,5,21),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,5,8,16} 16 8 24 ≤ 9 := (cost_basic {0,1,2,4,5,8,16} 16 8 24).trans (by decide +kernel)
theorem C3 : cash [(16,8,24),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C1 F2
theorem F3 : fee56 {0,1,2,4,5,8,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,5,8,16,24} 24 16 40).trans (by decide +kernel)
theorem C4 : cash [(24,16,40),(16,8,24),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,24}) (by decide +kernel) C3 F3
theorem T7_1192 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,4,5,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C6 : cash [(16,16,17),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F4
theorem T7_1194 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,5,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C7 : cash [(16,16,18),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F5
theorem T7_1195 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,5,8,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 20).trans (by decide +kernel)
theorem C8 : cash [(16,16,20),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F6
theorem T7_1196 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,5,8,16,32} 16 16 21 ≤ 9 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 21).trans (by decide +kernel)
theorem C9 : cash [(16,16,21),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F7
theorem T7_1197 : sieve roster 1 [(16,16,21),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,5,8,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,5,8,16} 16 16 32).trans (by decide +kernel)
theorem C10 : cash [(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C1 F8
theorem F9 : fee56 {0,1,2,4,5,8,16,32} 16 16 24 ≤ 10 := (cost_basic {0,1,2,4,5,8,16,32} 16 16 24).trans (by decide +kernel)
theorem C11 : cash [(16,16,24),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C10 F9
theorem T7_1198 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,5,8,16,32} 32 8 40 ≤ 10 := (cost_basic {0,1,2,4,5,8,16,32} 32 8 40).trans (by decide +kernel)
theorem C12 : cash [(32,8,40),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C10 F10
theorem T7_1199 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem T7_1193 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,24,48}) (ds:=[0,1,2,4,5,8,16,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1200 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32,48}) (ds:=[0,1,2,4,5,8,16,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1201 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32,64}) (ds:=[0,1,2,4,5,8,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_321 : sieve roster 2 [(16,8,24),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,24}) (ds:=[0,1,2,4,5,8,16,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1192
  · exact T7_1193
theorem T6_322 : sieve roster 2 [(16,16,32),(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32}) (ds:=[0,1,2,4,5,8,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,20),(16,16,21),(16,16,24),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1194
  · exact T7_1195
  · exact T7_1196
  · exact T7_1197
  · exact T7_1198
  · exact T7_1199
  · exact T7_1200
  · exact T7_1201
theorem T5_84 : sieve roster 3 [(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16}) (ds:=[0,1,2,4,5,8,16]) (mx:=16) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,5,21),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T6_320
  · exact T6_321
  · exact T6_322
theorem row5_84 : sieve roster 3 [(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := T5_84
end GP84
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP92
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 5 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5,8} 8 8 16 ≤ 7 := (cost_packed {0,1,2,4,5,8} 8 8 16 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,5,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,5,8,16} 16 5 21 ≤ 8 := (cost_basic {0,1,2,4,5,8,16} 16 5 21).trans (by decide +kernel)
theorem C2 : cash [(16,5,21),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C1 F1
theorem T6_342 : sieve roster 2 [(16,5,21),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,5,8,16} 16 8 24 ≤ 9 := (cost_basic {0,1,2,4,5,8,16} 16 8 24).trans (by decide +kernel)
theorem C3 : cash [(16,8,24),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C1 F2
theorem F3 : fee56 {0,1,2,4,5,8,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,5,8,16,24} 24 16 40).trans (by decide +kernel)
theorem C4 : cash [(24,16,40),(16,8,24),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,24}) (by decide +kernel) C3 F3
theorem T7_1247 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,4,5,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C6 : cash [(16,16,17),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F4
theorem T7_1249 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,5,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C7 : cash [(16,16,18),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F5
theorem T7_1250 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,5,8,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 20).trans (by decide +kernel)
theorem C8 : cash [(16,16,20),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F6
theorem T7_1251 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,5,8,16,32} 16 16 21 ≤ 9 := (cost_forced {0,1,2,4,5,8,16,32} 16 16 21).trans (by decide +kernel)
theorem C9 : cash [(16,16,21),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C5 F7
theorem T7_1252 : sieve roster 1 [(16,16,21),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,5,8,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,5,8,16} 16 16 32).trans (by decide +kernel)
theorem C10 : cash [(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,5,8,16}) (by decide +kernel) C1 F8
theorem F9 : fee56 {0,1,2,4,5,8,16,32} 16 16 24 ≤ 10 := (cost_basic {0,1,2,4,5,8,16,32} 16 16 24).trans (by decide +kernel)
theorem C11 : cash [(16,16,24),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C10 F9
theorem T7_1253 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,5,8,16,32} 32 8 40 ≤ 10 := (cost_basic {0,1,2,4,5,8,16,32} 32 8 40).trans (by decide +kernel)
theorem C12 : cash [(32,8,40),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,8,16,32}) (by decide +kernel) C10 F10
theorem T7_1254 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem T7_1248 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,24,48}) (ds:=[0,1,2,4,5,8,16,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1255 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32,48}) (ds:=[0,1,2,4,5,8,16,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1256 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32,64}) (ds:=[0,1,2,4,5,8,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_343 : sieve roster 2 [(16,8,24),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,24}) (ds:=[0,1,2,4,5,8,16,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1247
  · exact T7_1248
theorem T6_344 : sieve roster 2 [(16,16,32),(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16,32}) (ds:=[0,1,2,4,5,8,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,20),(16,16,21),(16,16,24),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1249
  · exact T7_1250
  · exact T7_1251
  · exact T7_1252
  · exact T7_1253
  · exact T7_1254
  · exact T7_1255
  · exact T7_1256
theorem T5_92 : sieve roster 3 [(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8,16}) (ds:=[0,1,2,4,5,8,16]) (mx:=16) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,5,21),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T6_342
  · exact T6_343
  · exact T6_344
theorem row5_92 : sieve roster 3 [(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := T5_92
end GP92
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP17
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 13 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,6,9,15} 9 9 18 ≤ 7 := (cost_packed {0,1,2,3,6,9,15} 9 9 18 12 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(9,9,18),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,9,15}) (by decide +kernel) C0 F0
theorem T6_35 : sieve roster 2 [(9,9,18),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,3,6,9,15,30} 15 15 17 ≤ 7 := (cost_forced {0,1,2,3,6,9,15,30} 15 15 17).trans (by decide +kernel)
theorem C3 : cash [(15,15,17),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,9,15,30}) (by decide +kernel) C2 F1
theorem T7_80 : sieve roster 1 [(15,15,17),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,3,6,9,15,30} 15 15 18 ≤ 8 := (cost_forced {0,1,2,3,6,9,15,30} 15 15 18).trans (by decide +kernel)
theorem C4 : cash [(15,15,18),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,9,15,30}) (by decide +kernel) C2 F2
theorem T7_81 : sieve roster 1 [(15,15,18),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,3,6,9,15,30} 15 15 21 ≤ 9 := (cost_forced {0,1,2,3,6,9,15,30} 15 15 21).trans (by decide +kernel)
theorem C5 : cash [(15,15,21),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,9,15,30}) (by decide +kernel) C2 F3
theorem T7_82 : sieve roster 1 [(15,15,21),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem T7_77 : sieve roster 1 [(21,21,42),(15,6,21),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,21,42}) (ds:=[0,1,2,3,6,9,15,21,42]) (mx:=42) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_78 : sieve roster 1 [(24,15,39),(15,9,24),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,24,39}) (ds:=[0,1,2,3,6,9,15,24,39]) (mx:=39) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_79 : sieve roster 1 [(24,24,48),(15,9,24),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,24,48}) (ds:=[0,1,2,3,6,9,15,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_83 : sieve roster 1 [(15,15,24),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,24,30}) (ds:=[0,1,2,3,6,9,15,24,30]) (mx:=30) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_84 : sieve roster 1 [(30,9,39),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,30,39}) (ds:=[0,1,2,3,6,9,15,30,39]) (mx:=39) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_85 : sieve roster 1 [(30,15,45),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,30,45}) (ds:=[0,1,2,3,6,9,15,30,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_86 : sieve roster 1 [(30,30,60),(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,30,60}) (ds:=[0,1,2,3,6,9,15,30,60]) (mx:=60) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_36 : sieve roster 2 [(15,6,21),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,21}) (ds:=[0,1,2,3,6,9,15,21]) (mx:=21) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(21,21,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_77
theorem T6_37 : sieve roster 2 [(15,9,24),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,24}) (ds:=[0,1,2,3,6,9,15,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,15,39),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_78
  · exact T7_79
theorem T6_38 : sieve roster 2 [(15,15,30),(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,30}) (ds:=[0,1,2,3,6,9,15,30]) (mx:=30) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,17),(15,15,18),(15,15,21),(15,15,24),(30,9,39),(30,15,45),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_80
  · exact T7_81
  · exact T7_82
  · exact T7_83
  · exact T7_84
  · exact T7_85
  · exact T7_86
theorem T5_17 : sieve roster 3 [(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15}) (ds:=[0,1,2,3,6,9,15]) (mx:=15) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,9,18),(15,6,21),(15,9,24),(15,15,30)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_35
  · exact T6_36
  · exact T6_37
  · exact T6_38
theorem row5_17 : sieve roster 3 [(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := T5_17
end GP17
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP7
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(3,2,5),(2,1,3),(1,1,2)] ≤ 1 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,5} 5 5 10 ≤ 4 := (cost_cut {0,1,2,3,5} 5 5 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 5 := tab_cons (D:={0,1,2,3,5}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,3,5,10} 10 5 15 ≤ 7 := (cost_basic {0,1,2,3,5,10} 10 5 15).trans (by decide +kernel)
theorem C2 : cash [(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,3,5,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,3,5,10,15} 10 10 20 ≤ 8 := (cost_basic {0,1,2,3,5,10,15} 10 10 20).trans (by decide +kernel)
theorem C3 : cash [(10,10,20),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,5,10,15}) (by decide +kernel) C2 F2
theorem T6_9 : sieve roster 2 [(10,10,20),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,3,5,10,15} 15 5 20 ≤ 8 := (cost_basic {0,1,2,3,5,10,15} 15 5 20).trans (by decide +kernel)
theorem C4 : cash [(15,5,20),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,5,10,15}) (by decide +kernel) C2 F3
theorem T6_10 : sieve roster 2 [(15,5,20),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,3,5,10,15} 15 10 25 ≤ 9 := (cost_basic {0,1,2,3,5,10,15} 15 10 25).trans (by decide +kernel)
theorem C5 : cash [(15,10,25),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,5,10,15}) (by decide +kernel) C2 F4
theorem F5 : fee56 {0,1,2,3,5,10,15,25} 25 15 40 ≤ 11 := (cost_basic {0,1,2,3,5,10,15,25} 25 15 40).trans (by decide +kernel)
theorem C6 : cash [(25,15,40),(15,10,25),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,15,25}) (by decide +kernel) C5 F5
theorem T7_13 : sieve roster 1 [(25,15,40),(15,10,25),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem C7 : cash [(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F6 : fee56 {0,1,2,3,5,10,15,30} 15 15 17 ≤ 7 := (cost_forced {0,1,2,3,5,10,15,30} 15 15 17).trans (by decide +kernel)
theorem C8 : cash [(15,15,17),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,5,10,15,30}) (by decide +kernel) C7 F6
theorem T7_15 : sieve roster 1 [(15,15,17),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,3,5,10,15,30} 15 15 18 ≤ 8 := (cost_forced {0,1,2,3,5,10,15,30} 15 15 18).trans (by decide +kernel)
theorem C9 : cash [(15,15,18),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,5,10,15,30}) (by decide +kernel) C7 F7
theorem T7_16 : sieve roster 1 [(15,15,18),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,3,5,10,15,30} 15 15 19 ≤ 8 := (cost_forced {0,1,2,3,5,10,15,30} 15 15 19).trans (by decide +kernel)
theorem C10 : cash [(15,15,19),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,5,10,15,30}) (by decide +kernel) C7 F8
theorem T7_17 : sieve roster 1 [(15,15,19),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,3,5,10,15,30} 15 15 20 ≤ 9 := (cost_forced {0,1,2,3,5,10,15,30} 15 15 20).trans (by decide +kernel)
theorem C11 : cash [(15,15,20),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,15,30}) (by decide +kernel) C7 F9
theorem T7_18 : sieve roster 1 [(15,15,20),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,3,5,10,15} 15 15 30 ≤ 10 := (cost_basic {0,1,2,3,5,10,15} 15 15 30).trans (by decide +kernel)
theorem C12 : cash [(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,5,10,15}) (by decide +kernel) C2 F10
theorem F11 : fee56 {0,1,2,3,5,10,15,30} 15 15 25 ≤ 10 := (cost_basic {0,1,2,3,5,10,15,30} 15 15 25).trans (by decide +kernel)
theorem C13 : cash [(15,15,25),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,15,30}) (by decide +kernel) C12 F11
theorem T7_19 : sieve roster 1 [(15,15,25),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,3,5,10,15,30} 30 10 40 ≤ 10 := (cost_basic {0,1,2,3,5,10,15,30} 30 10 40).trans (by decide +kernel)
theorem C14 : cash [(30,10,40),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,15,30}) (by decide +kernel) C12 F12
theorem T7_20 : sieve roster 1 [(30,10,40),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem T7_14 : sieve roster 1 [(25,25,50),(15,10,25),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,15,25,50}) (ds:=[0,1,2,3,5,10,15,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_21 : sieve roster 1 [(30,15,45),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,15,30,45}) (ds:=[0,1,2,3,5,10,15,30,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_22 : sieve roster 1 [(30,30,60),(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,15,30,60}) (ds:=[0,1,2,3,5,10,15,30,60]) (mx:=60) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_11 : sieve roster 2 [(15,10,25),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,15,25}) (ds:=[0,1,2,3,5,10,15,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,15,40),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_13
  · exact T7_14
theorem T6_12 : sieve roster 2 [(15,15,30),(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,15,30}) (ds:=[0,1,2,3,5,10,15,30]) (mx:=30) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,17),(15,15,18),(15,15,19),(15,15,20),(15,15,25),(30,10,40),(30,15,45),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_15
  · exact T7_16
  · exact T7_17
  · exact T7_18
  · exact T7_19
  · exact T7_20
  · exact T7_21
  · exact T7_22
theorem T5_7 : sieve roster 3 [(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,15}) (ds:=[0,1,2,3,5,10,15]) (mx:=15) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(15,5,20),(15,10,25),(15,15,30)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_9
  · exact T6_10
  · exact T6_11
  · exact T6_12
theorem row5_7 : sieve roster 3 [(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := T5_7
end GP7
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP13
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)] ≤ 13 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,6,8,16} 8 8 14 ≤ 7 := (cost_packed {0,1,2,3,6,8,16} 8 8 14 9 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,14),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,8,16}) (by decide +kernel) C0 F0
theorem T6_26 : sieve roster 2 [(8,8,14),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,3,6,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,3,6,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C3 : cash [(16,16,17),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,8,16,32}) (by decide +kernel) C2 F1
theorem T7_61 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,3,6,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,3,6,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C4 : cash [(16,16,18),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,8,16,32}) (by decide +kernel) C2 F2
theorem T7_62 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,3,6,8,16,32} 16 16 19 ≤ 8 := (cost_forced {0,1,2,3,6,8,16,32} 16 16 19).trans (by decide +kernel)
theorem C5 : cash [(16,16,19),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,8,16,32}) (by decide +kernel) C2 F3
theorem T7_63 : sieve roster 1 [(16,16,19),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,3,6,8,16,32} 16 16 22 ≤ 9 := (cost_forced {0,1,2,3,6,8,16,32} 16 16 22).trans (by decide +kernel)
theorem C6 : cash [(16,16,22),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,8,16,32}) (by decide +kernel) C2 F4
theorem T7_64 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem T7_58 : sieve roster 1 [(22,22,44),(16,6,22),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,22,44}) (ds:=[0,1,2,3,6,8,16,22,44]) (mx:=44) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_59 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,24,40}) (ds:=[0,1,2,3,6,8,16,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_60 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,24,48}) (ds:=[0,1,2,3,6,8,16,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_65 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,24,32}) (ds:=[0,1,2,3,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_66 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,32,40}) (ds:=[0,1,2,3,6,8,16,32,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_67 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,32,48}) (ds:=[0,1,2,3,6,8,16,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_68 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,32,64}) (ds:=[0,1,2,3,6,8,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_27 : sieve roster 2 [(16,6,22),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,22}) (ds:=[0,1,2,3,6,8,16,22]) (mx:=22) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_58
theorem T6_28 : sieve roster 2 [(16,8,24),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,24}) (ds:=[0,1,2,3,6,8,16,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_59
  · exact T7_60
theorem T6_29 : sieve roster 2 [(16,16,32),(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16,32}) (ds:=[0,1,2,3,6,8,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,19),(16,16,22),(16,16,24),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_61
  · exact T7_62
  · exact T7_63
  · exact T7_64
  · exact T7_65
  · exact T7_66
  · exact T7_67
  · exact T7_68
theorem T5_13 : sieve roster 3 [(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8,16}) (ds:=[0,1,2,3,6,8,16]) (mx:=16) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,14),(16,6,22),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_26
  · exact T6_27
  · exact T6_28
  · exact T6_29
theorem row5_13 : sieve roster 3 [(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := T5_13
end GP13
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP99
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 1 9 ≤ 2 := (cost_cut {0,1,2,4,8} 8 1 9 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 6 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,9} 8 8 16 ≤ 6 := (cost_basic {0,1,2,4,8,9} 8 8 16).trans (by decide +kernel)
theorem C2 : cash [(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,9}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,9,16} 9 9 18 ≤ 8 := (cost_basic {0,1,2,4,8,9,16} 9 9 18).trans (by decide +kernel)
theorem C3 : cash [(9,9,18),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C2 F2
theorem T6_362 : sieve roster 2 [(9,9,18),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,9,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,9,16} 16 8 24).trans (by decide +kernel)
theorem C4 : cash [(16,8,24),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C2 F3
theorem T6_363 : sieve roster 2 [(16,8,24),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,9} 8 8 16 ≤ 5 := (cost_packed {0,1,2,4,8,9} 8 8 16 0 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,8,9}) (by decide +kernel) C1 F4
theorem F5 : fee56 {0,1,2,4,8,9,16} 16 9 25 ≤ 9 := (cost_basic {0,1,2,4,8,9,16} 16 9 25).trans (by decide +kernel)
theorem C6 : cash [(16,9,25),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C5 F5
theorem T6_364 : sieve roster 2 [(16,9,25),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem C7 : cash [(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F6 : fee56 {0,1,2,4,8,9,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 17).trans (by decide +kernel)
theorem C8 : cash [(16,16,17),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C7 F6
theorem T7_1302 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,9,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 18).trans (by decide +kernel)
theorem C9 : cash [(16,16,18),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C7 F7
theorem T7_1303 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,9,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 20).trans (by decide +kernel)
theorem C10 : cash [(16,16,20),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C7 F8
theorem T7_1304 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,9,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 24).trans (by decide +kernel)
theorem C11 : cash [(16,16,24),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C7 F9
theorem T7_1305 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,9,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,9,16} 16 16 32).trans (by decide +kernel)
theorem C12 : cash [(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C2 F10
theorem F11 : fee56 {0,1,2,4,8,9,16,32} 16 16 25 ≤ 10 := (cost_basic {0,1,2,4,8,9,16,32} 16 16 25).trans (by decide +kernel)
theorem C13 : cash [(16,16,25),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C12 F11
theorem T7_1306 : sieve roster 1 [(16,16,25),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,9,16,32} 32 9 41 ≤ 10 := (cost_basic {0,1,2,4,8,9,16,32} 32 9 41).trans (by decide +kernel)
theorem C14 : cash [(32,9,41),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C12 F12
theorem T7_1307 : sieve roster 1 [(32,9,41),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem C15 : cash [(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C5 F10
theorem F13 : fee56 {0,1,2,4,8,9,16,32} 32 16 48 ≤ 11 := (cost_basic {0,1,2,4,8,9,16,32} 32 16 48).trans (by decide +kernel)
theorem C16 : cash [(32,16,48),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C15 F13
theorem T7_1308 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem T7_1309 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,64}) (ds:=[0,1,2,4,8,9,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_365 : sieve roster 2 [(16,16,32),(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32}) (ds:=[0,1,2,4,8,9,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,20),(16,16,24),(16,16,25),(32,9,41),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1302
  · exact T7_1303
  · exact T7_1304
  · exact T7_1305
  · exact T7_1306
  · exact T7_1307
  · exact T7_1308
  · exact T7_1309
theorem T5_99 : sieve roster 3 [(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16}) (ds:=[0,1,2,4,8,9,16]) (mx:=16) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,9,18),(16,8,24),(16,9,25),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_362
  · exact T6_363
  · exact T6_364
  · exact T6_365
theorem row5_99 : sieve roster 3 [(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := T5_99
end GP99
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP137
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16} 8 1 9 ≤ 2 := (cost_cut {0,1,2,4,8,16} 8 1 9 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,9,16} 9 9 18 ≤ 8 := (cost_basic {0,1,2,4,8,9,16} 9 9 18).trans (by decide +kernel)
theorem C2 : cash [(9,9,18),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F1
theorem T6_579 : sieve roster 2 [(9,9,18),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,9,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,9,16} 16 8 24).trans (by decide +kernel)
theorem C3 : cash [(16,8,24),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F2
theorem T6_580 : sieve roster 2 [(16,8,24),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,9,16} 16 9 25 ≤ 9 := (cost_basic {0,1,2,4,8,9,16} 16 9 25).trans (by decide +kernel)
theorem C4 : cash [(16,9,25),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,9,16,25} 25 16 41 ≤ 11 := (cost_basic {0,1,2,4,8,9,16,25} 25 16 41).trans (by decide +kernel)
theorem C5 : cash [(25,16,41),(16,9,25),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,25}) (by decide +kernel) C4 F4
theorem T7_2153 : sieve roster 1 [(25,16,41),(16,9,25),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem C6 : cash [(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F5 : fee56 {0,1,2,4,8,9,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 17).trans (by decide +kernel)
theorem C7 : cash [(16,16,17),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C6 F5
theorem T7_2155 : sieve roster 1 [(16,16,17),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,9,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 18).trans (by decide +kernel)
theorem C8 : cash [(16,16,18),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C6 F6
theorem T7_2156 : sieve roster 1 [(16,16,18),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,9,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 20).trans (by decide +kernel)
theorem C9 : cash [(16,16,20),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C6 F7
theorem T7_2157 : sieve roster 1 [(16,16,20),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,9,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 24).trans (by decide +kernel)
theorem C10 : cash [(16,16,24),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C6 F8
theorem T7_2158 : sieve roster 1 [(16,16,24),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,9,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,9,16} 16 16 32).trans (by decide +kernel)
theorem C11 : cash [(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F9
theorem F10 : fee56 {0,1,2,4,8,9,16,32} 16 16 25 ≤ 10 := (cost_basic {0,1,2,4,8,9,16,32} 16 16 25).trans (by decide +kernel)
theorem C12 : cash [(16,16,25),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C11 F10
theorem T7_2159 : sieve roster 1 [(16,16,25),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,9,16,32} 32 9 41 ≤ 10 := (cost_basic {0,1,2,4,8,9,16,32} 32 9 41).trans (by decide +kernel)
theorem C13 : cash [(32,9,41),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C11 F11
theorem T7_2160 : sieve roster 1 [(32,9,41),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem T7_2154 : sieve roster 1 [(25,25,50),(16,9,25),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,25,50}) (ds:=[0,1,2,4,8,9,16,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2161 : sieve roster 1 [(32,16,48),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,48}) (ds:=[0,1,2,4,8,9,16,32,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2162 : sieve roster 1 [(32,32,64),(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,64}) (ds:=[0,1,2,4,8,9,16,32,64]) (mx:=64) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_581 : sieve roster 2 [(16,9,25),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,25}) (ds:=[0,1,2,4,8,9,16,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,16,41),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2153
  · exact T7_2154
theorem T6_582 : sieve roster 2 [(16,16,32),(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32}) (ds:=[0,1,2,4,8,9,16,32]) (mx:=32) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,17),(16,16,18),(16,16,20),(16,16,24),(16,16,25),(32,9,41),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2155
  · exact T7_2156
  · exact T7_2157
  · exact T7_2158
  · exact T7_2159
  · exact T7_2160
  · exact T7_2161
  · exact T7_2162
theorem T5_137 : sieve roster 3 [(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16}) (ds:=[0,1,2,4,8,9,16]) (mx:=16) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,9,18),(16,8,24),(16,9,25),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_579
  · exact T6_580
  · exact T6_581
  · exact T6_582
theorem row5_137 : sieve roster 3 [(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_137
end GP137
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP136
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(4,4,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 4 4 7 [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T5_136 : sieve roster 3 [(4,4,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 3 B0
theorem row5_136 : sieve roster 3 [(4,4,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_136
end GP136
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP142
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(8,8,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 8 7 [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T5_142 : sieve roster 3 [(8,8,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 3 B0
theorem row5_142 : sieve roster 3 [(8,8,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_142
end GP142
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP125
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(8,4,11),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 4 11 [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T5_125 : sieve roster 3 [(8,4,11),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 3 B0
theorem row5_125 : sieve roster 3 [(8,4,11),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_125
end GP125
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP62
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,10} 6 6 12 ≤ 5 := (cost_cut {0,1,2,4,6,10} 6 6 12 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,10,12} 10 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,12} 10 6 16).trans (by decide +kernel)
theorem C2 : cash [(10,6,16),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F1
theorem T6_187 : sieve roster 2 [(10,6,16),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,4,6} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C3 F2
theorem C5 : cash [(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C4 F0
theorem F3 : fee56 {0,1,2,4,6,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 10 10 20).trans (by decide +kernel)
theorem C6 : cash [(10,10,20),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F3
theorem T6_188 : sieve roster 2 [(10,10,20),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,10,12} 12 4 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,12} 12 4 16).trans (by decide +kernel)
theorem C7 : cash [(12,4,16),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F4
theorem T6_189 : sieve roster 2 [(12,4,16),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,10,12} 12 6 18 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 12 6 18).trans (by decide +kernel)
theorem C8 : cash [(12,6,18),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F5
theorem T6_190 : sieve roster 2 [(12,6,18),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,10} 6 6 12 ≤ 4 := (cost_packed {0,1,2,4,6,10} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C9 : cash [(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C4 F6
theorem F7 : fee56 {0,1,2,4,6,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,6,10,12} 12 10 22).trans (by decide +kernel)
theorem C10 : cash [(12,10,22),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C9 F7
theorem T6_191 : sieve roster 2 [(12,10,22),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,6,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,6,10,12} 12 12 24).trans (by decide +kernel)
theorem C11 : cash [(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F8
theorem F9 : fee56 {0,1,2,4,6,10,12,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,10,12,24} 24 6 30).trans (by decide +kernel)
theorem C12 : cash [(24,6,30),(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C11 F9
theorem T7_613 : sieve roster 1 [(24,6,30),(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F8
theorem F10 : fee56 {0,1,2,4,6,10,12,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,6,10,12,24} 24 10 34).trans (by decide +kernel)
theorem C14 : cash [(24,10,34),(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C13 F10
theorem T7_614 : sieve roster 1 [(24,10,34),(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem C15 : cash [(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C9 F8
theorem F11 : fee56 {0,1,2,4,6,10,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,6,10,12,24} 24 12 36).trans (by decide +kernel)
theorem C16 : cash [(24,12,36),(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C15 F11
theorem T7_615 : sieve roster 1 [(24,12,36),(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem T7_616 : sieve roster 1 [(24,24,48),(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,48}) (ds:=[0,1,2,4,6,10,12,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_192 : sieve roster 2 [(12,12,24),(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24}) (ds:=[0,1,2,4,6,10,12,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,6,30),(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_613
  · exact T7_614
  · exact T7_615
  · exact T7_616
theorem T5_62 : sieve roster 3 [(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12}) (ds:=[0,1,2,4,6,10,12]) (mx:=12) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,6,16),(10,10,20),(12,4,16),(12,6,18),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_187
  · exact T6_188
  · exact T6_189
  · exact T6_190
  · exact T6_191
  · exact T6_192
theorem row5_62 : sieve roster 3 [(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := T5_62
end GP62
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP71
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,12} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6,12} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,10,12} 10 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,12} 10 6 16).trans (by decide +kernel)
theorem C2 : cash [(10,6,16),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F1
theorem T6_236 : sieve roster 2 [(10,6,16),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,4,6} 6 6 12 ≤ 5 := (cost_packed {0,1,2,4,6} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C3 F2
theorem C5 : cash [(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C4 F0
theorem F3 : fee56 {0,1,2,4,6,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 10 10 20).trans (by decide +kernel)
theorem C6 : cash [(10,10,20),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F3
theorem T6_237 : sieve roster 2 [(10,10,20),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,10,12} 12 4 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,12} 12 4 16).trans (by decide +kernel)
theorem C7 : cash [(12,4,16),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F4
theorem T6_238 : sieve roster 2 [(12,4,16),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,10,12} 12 6 18 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 12 6 18).trans (by decide +kernel)
theorem C8 : cash [(12,6,18),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F5
theorem T6_239 : sieve roster 2 [(12,6,18),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,6,10,12} 12 10 22).trans (by decide +kernel)
theorem C9 : cash [(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F6
theorem F7 : fee56 {0,1,2,4,6,10,12,22} 22 10 32 ≤ 10 := (cost_basic {0,1,2,4,6,10,12,22} 22 10 32).trans (by decide +kernel)
theorem C10 : cash [(22,10,32),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,22}) (by decide +kernel) C9 F7
theorem T7_792 : sieve roster 1 [(22,10,32),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem C11 : cash [(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F6
theorem F8 : fee56 {0,1,2,4,6,10,12,22} 22 12 34 ≤ 11 := (cost_basic {0,1,2,4,6,10,12,22} 22 12 34).trans (by decide +kernel)
theorem C12 : cash [(22,12,34),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,22}) (by decide +kernel) C11 F8
theorem T7_793 : sieve roster 1 [(22,12,34),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,6,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,6,10,12} 12 12 24).trans (by decide +kernel)
theorem C13 : cash [(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F9
theorem F10 : fee56 {0,1,2,4,6,10,12,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,10,12,24} 24 6 30).trans (by decide +kernel)
theorem C14 : cash [(24,6,30),(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C13 F10
theorem T7_795 : sieve roster 1 [(24,6,30),(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem C15 : cash [(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F9
theorem F11 : fee56 {0,1,2,4,6,10,12,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,6,10,12,24} 24 10 34).trans (by decide +kernel)
theorem C16 : cash [(24,10,34),(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C15 F11
theorem T7_796 : sieve roster 1 [(24,10,34),(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,6,10,12,22} 22 22 44 ≤ 12 := (cost_basic {0,1,2,4,6,10,12,22} 22 22 44).trans (by decide +kernel)
theorem C17 : cash [(22,22,44),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,10,12,22}) (by decide +kernel) C9 F12
theorem F13 : fee56 {0,1,2,4,6,10,12,22,44} 44 12 56 ≤ 12 := (cost_basic {0,1,2,4,6,10,12,22,44} 44 12 56).trans (by decide +kernel)
theorem C18 : cash [(44,12,56),(22,22,44),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,12,22,44}) (by decide +kernel) C17 F13
theorem L8_168 : sieve roster 0 [(44,12,56),(22,22,44),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C18 (by decide +kernel)
theorem T7_794 : sieve roster 1 [(22,22,44),(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,22,44}) (ds:=[0,1,2,4,6,10,12,22,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_168
theorem T7_797 : sieve roster 1 [(24,12,36),(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,36}) (ds:=[0,1,2,4,6,10,12,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_798 : sieve roster 1 [(24,24,48),(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,48}) (ds:=[0,1,2,4,6,10,12,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_240 : sieve roster 2 [(12,10,22),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,22}) (ds:=[0,1,2,4,6,10,12,22]) (mx:=22) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,10,32),(22,12,34),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_792
  · exact T7_793
  · exact T7_794
theorem T6_241 : sieve roster 2 [(12,12,24),(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24}) (ds:=[0,1,2,4,6,10,12,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,6,30),(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_795
  · exact T7_796
  · exact T7_797
  · exact T7_798
theorem T5_71 : sieve roster 3 [(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12}) (ds:=[0,1,2,4,6,10,12]) (mx:=12) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,6,16),(10,10,20),(12,4,16),(12,6,18),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_236
  · exact T6_237
  · exact T6_238
  · exact T6_239
  · exact T6_240
  · exact T6_241
theorem row5_71 : sieve roster 3 [(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_71
end GP71
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP74
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,12} 6 6 10 ≤ 4 := (cost_packed {0,1,2,4,6,12} 6 6 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,10,12} 10 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,12} 10 6 16).trans (by decide +kernel)
theorem C2 : cash [(10,6,16),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F1
theorem T6_245 : sieve roster 2 [(10,6,16),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,4,6} 6 6 12 ≤ 5 := (cost_packed {0,1,2,4,6} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C3 F2
theorem C5 : cash [(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C4 F0
theorem F3 : fee56 {0,1,2,4,6,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 10 10 20).trans (by decide +kernel)
theorem C6 : cash [(10,10,20),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F3
theorem T6_246 : sieve roster 2 [(10,10,20),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,10,12} 12 4 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,12} 12 4 16).trans (by decide +kernel)
theorem C7 : cash [(12,4,16),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F4
theorem T6_247 : sieve roster 2 [(12,4,16),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,10,12} 12 6 18 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 12 6 18).trans (by decide +kernel)
theorem C8 : cash [(12,6,18),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F5
theorem T6_248 : sieve roster 2 [(12,6,18),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,6,10,12} 12 10 22).trans (by decide +kernel)
theorem C9 : cash [(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F6
theorem F7 : fee56 {0,1,2,4,6,10,12,22} 22 10 32 ≤ 10 := (cost_basic {0,1,2,4,6,10,12,22} 22 10 32).trans (by decide +kernel)
theorem C10 : cash [(22,10,32),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,22}) (by decide +kernel) C9 F7
theorem T7_809 : sieve roster 1 [(22,10,32),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem C11 : cash [(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F6
theorem F8 : fee56 {0,1,2,4,6,10,12,22} 22 12 34 ≤ 11 := (cost_basic {0,1,2,4,6,10,12,22} 22 12 34).trans (by decide +kernel)
theorem C12 : cash [(22,12,34),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,22}) (by decide +kernel) C11 F8
theorem T7_810 : sieve roster 1 [(22,12,34),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,6,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,6,10,12} 12 12 24).trans (by decide +kernel)
theorem C13 : cash [(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F9
theorem F10 : fee56 {0,1,2,4,6,10,12,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,10,12,24} 24 6 30).trans (by decide +kernel)
theorem C14 : cash [(24,6,30),(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C13 F10
theorem T7_812 : sieve roster 1 [(24,6,30),(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem C15 : cash [(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C5 F9
theorem F11 : fee56 {0,1,2,4,6,10,12,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,6,10,12,24} 24 10 34).trans (by decide +kernel)
theorem C16 : cash [(24,10,34),(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C15 F11
theorem T7_813 : sieve roster 1 [(24,10,34),(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,6,10,12,22} 22 22 44 ≤ 12 := (cost_basic {0,1,2,4,6,10,12,22} 22 22 44).trans (by decide +kernel)
theorem C17 : cash [(22,22,44),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,10,12,22}) (by decide +kernel) C9 F12
theorem F13 : fee56 {0,1,2,4,6,10,12,22,44} 44 12 56 ≤ 12 := (cost_basic {0,1,2,4,6,10,12,22,44} 44 12 56).trans (by decide +kernel)
theorem C18 : cash [(44,12,56),(22,22,44),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,12,22,44}) (by decide +kernel) C17 F13
theorem L8_170 : sieve roster 0 [(44,12,56),(22,22,44),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C18 (by decide +kernel)
theorem T7_811 : sieve roster 1 [(22,22,44),(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,22,44}) (ds:=[0,1,2,4,6,10,12,22,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_170
theorem T7_814 : sieve roster 1 [(24,12,36),(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,36}) (ds:=[0,1,2,4,6,10,12,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_815 : sieve roster 1 [(24,24,48),(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,48}) (ds:=[0,1,2,4,6,10,12,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_249 : sieve roster 2 [(12,10,22),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,22}) (ds:=[0,1,2,4,6,10,12,22]) (mx:=22) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,10,32),(22,12,34),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_809
  · exact T7_810
  · exact T7_811
theorem T6_250 : sieve roster 2 [(12,12,24),(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24}) (ds:=[0,1,2,4,6,10,12,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,6,30),(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_812
  · exact T7_813
  · exact T7_814
  · exact T7_815
theorem T5_74 : sieve roster 3 [(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12}) (ds:=[0,1,2,4,6,10,12]) (mx:=12) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,6,16),(10,10,20),(12,4,16),(12,6,18),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_245
  · exact T6_246
  · exact T6_247
  · exact T6_248
  · exact T6_249
  · exact T6_250
theorem row5_74 : sieve roster 3 [(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_74
end GP74
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP124
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12} 8 4 10 ≤ 4 := (cost_packed {0,1,2,4,8,12} 8 4 10 0 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10,12} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,12} 10 8 18).trans (by decide +kernel)
theorem C2 : cash [(10,8,18),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F1
theorem T6_472 : sieve roster 2 [(10,8,18),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,10,12} 12 4 16 ≤ 7 := (cost_basic {0,1,2,4,8,10,12} 12 4 16).trans (by decide +kernel)
theorem C3 : cash [(12,4,16),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F2
theorem T6_474 : sieve roster 2 [(12,4,16),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 10 10 20).trans (by decide +kernel)
theorem C4 : cash [(10,10,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,10,12,20} 20 12 32 ≤ 11 := (cost_basic {0,1,2,4,8,10,12,20} 20 12 32).trans (by decide +kernel)
theorem C5 : cash [(20,12,32),(10,10,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,20}) (by decide +kernel) C4 F4
theorem T7_1656 : sieve roster 1 [(20,12,32),(10,10,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,10,12} 12 8 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 12 8 20).trans (by decide +kernel)
theorem C6 : cash [(12,8,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F5
theorem C7 : cash [(20,12,32),(12,8,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,20}) (by decide +kernel) C6 F4
theorem T7_1659 : sieve roster 1 [(20,12,32),(12,8,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,8,10,12} 12 10 22).trans (by decide +kernel)
theorem C8 : cash [(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F6
theorem F7 : fee56 {0,1,2,4,8,10,12,22} 22 10 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,12,22} 22 10 32).trans (by decide +kernel)
theorem C9 : cash [(22,10,32),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,22}) (by decide +kernel) C8 F7
theorem T7_1661 : sieve roster 1 [(22,10,32),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,8,10,12} 12 12 24).trans (by decide +kernel)
theorem C10 : cash [(12,12,24),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C1 F8
theorem F9 : fee56 {0,1,2,4,8,10,12,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,10,12,24} 24 8 32).trans (by decide +kernel)
theorem C11 : cash [(24,8,32),(12,12,24),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,24}) (by decide +kernel) C10 F9
theorem T7_1664 : sieve roster 1 [(24,8,32),(12,12,24),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,10,12,22} 22 12 34 ≤ 11 := (cost_basic {0,1,2,4,8,10,12,22} 22 12 34).trans (by decide +kernel)
theorem C12 : cash [(22,12,34),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,10,12,22}) (by decide +kernel) C8 F10
theorem F11 : fee56 {0,1,2,4,8,10,12,22,34} 34 22 56 ≤ 13 := (cost_basic {0,1,2,4,8,10,12,22,34} 34 22 56).trans (by decide +kernel)
theorem C13 : cash [(34,22,56),(22,12,34),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,12,22,34}) (by decide +kernel) C12 F11
theorem L8_428 : sieve roster 0 [(34,22,56),(22,12,34),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C13 (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,8,10,12,22} 22 22 44 ≤ 12 := (cost_basic {0,1,2,4,8,10,12,22} 22 22 44).trans (by decide +kernel)
theorem C14 : cash [(22,22,44),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,10,12,22}) (by decide +kernel) C8 F12
theorem F13 : fee56 {0,1,2,4,8,10,12,22,44} 44 12 56 ≤ 12 := (cost_basic {0,1,2,4,8,10,12,22,44} 44 12 56).trans (by decide +kernel)
theorem C15 : cash [(44,12,56),(22,22,44),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,12,22,44}) (by decide +kernel) C14 F13
theorem L8_429 : sieve roster 0 [(44,12,56),(22,22,44),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C15 (by decide +kernel)
theorem T7_1657 : sieve roster 1 [(20,20,40),(10,10,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20,40}) (ds:=[0,1,2,4,8,10,12,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1660 : sieve roster 1 [(20,20,40),(12,8,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20,40}) (ds:=[0,1,2,4,8,10,12,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1662 : sieve roster 1 [(22,12,34),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,22,34}) (ds:=[0,1,2,4,8,10,12,22,34]) (mx:=34) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(34,22,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_428
theorem T7_1663 : sieve roster 1 [(22,22,44),(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,22,44}) (ds:=[0,1,2,4,8,10,12,22,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_429
theorem T7_1665 : sieve roster 1 [(24,10,34),(12,12,24),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,34}) (ds:=[0,1,2,4,8,10,12,24,34]) (mx:=34) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1666 : sieve roster 1 [(24,12,36),(12,12,24),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,36}) (ds:=[0,1,2,4,8,10,12,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1667 : sieve roster 1 [(24,24,48),(12,12,24),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,48}) (ds:=[0,1,2,4,8,10,12,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_473 : sieve roster 2 [(10,10,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20}) (ds:=[0,1,2,4,8,10,12,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1656
  · exact T7_1657
theorem T6_475 : sieve roster 2 [(12,8,20),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20}) (ds:=[0,1,2,4,8,10,12,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1659
  · exact T7_1660
theorem T6_476 : sieve roster 2 [(12,10,22),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,22}) (ds:=[0,1,2,4,8,10,12,22]) (mx:=22) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,10,32),(22,12,34),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1661
  · exact T7_1662
  · exact T7_1663
theorem T6_477 : sieve roster 2 [(12,12,24),(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24}) (ds:=[0,1,2,4,8,10,12,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,8,32),(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1664
  · exact T7_1665
  · exact T7_1666
  · exact T7_1667
theorem T5_124 : sieve roster 3 [(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12}) (ds:=[0,1,2,4,8,10,12]) (mx:=12) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,8,18),(10,10,20),(12,4,16),(12,8,20),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_472
  · exact T6_473
  · exact T6_474
  · exact T6_475
  · exact T6_476
  · exact T6_477
theorem row5_124 : sieve roster 3 [(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_124
end GP124
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP50
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6} 4 4 8 ≤ 2 := (cost_cut {0,1,2,4,6} 4 4 8 6 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 5 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,8} 8 8 16 ≤ 8 := (cost_basic {0,1,2,4,6,8} 8 8 16).trans (by decide +kernel)
theorem C2 : cash [(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,6,8}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,6,8,16} 8 6 14 ≤ 7 := (cost_basic {0,1,2,4,6,8,16} 8 6 14).trans (by decide +kernel)
theorem C3 : cash [(8,6,14),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C2 F2
theorem T6_156 : sieve roster 2 [(8,6,14),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,6,8,16} 8 8 14 ≤ 7 := (cost_packed {0,1,2,4,6,8,16} 8 8 14 10 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(8,8,14),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C2 F3
theorem T6_157 : sieve roster 2 [(8,8,14),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,8,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,6,8,16} 16 4 20).trans (by decide +kernel)
theorem C5 : cash [(16,4,20),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C2 F4
theorem T6_158 : sieve roster 2 [(16,4,20),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,8,16} 16 6 22 ≤ 8 := (cost_basic {0,1,2,4,6,8,16} 16 6 22).trans (by decide +kernel)
theorem C6 : cash [(16,6,22),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C2 F5
theorem F6 : fee56 {0,1,2,4,6,8,16,22} 22 16 38 ≤ 11 := (cost_basic {0,1,2,4,6,8,16,22} 22 16 38).trans (by decide +kernel)
theorem C7 : cash [(22,16,38),(16,6,22),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,22}) (by decide +kernel) C6 F6
theorem T7_531 : sieve roster 1 [(22,16,38),(16,6,22),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,8,16} 16 8 24 ≤ 9 := (cost_basic {0,1,2,4,6,8,16} 16 8 24).trans (by decide +kernel)
theorem C8 : cash [(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C2 F7
theorem F8 : fee56 {0,1,2,4,6,8,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,8,16,24} 16 16 32).trans (by decide +kernel)
theorem C9 : cash [(16,16,32),(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,24}) (by decide +kernel) C8 F8
theorem T7_533 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,6,8,16,24} 24 8 32 ≤ 10 := (cost_basic {0,1,2,4,6,8,16,24} 24 8 32).trans (by decide +kernel)
theorem C10 : cash [(24,8,32),(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,24}) (by decide +kernel) C8 F9
theorem T7_534 : sieve roster 1 [(24,8,32),(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,6,8,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,8,16} 16 16 32).trans (by decide +kernel)
theorem C11 : cash [(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C2 F10
theorem F11 : fee56 {0,1,2,4,6,8,16,32} 16 8 24 ≤ 9 := (cost_basic {0,1,2,4,6,8,16,32} 16 8 24).trans (by decide +kernel)
theorem C12 : cash [(16,8,24),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C11 F11
theorem T7_537 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,6,8,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 15).trans (by decide +kernel)
theorem C14 : cash [(16,16,15),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C13 F12
theorem T7_538 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,6,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C15 : cash [(16,16,17),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C13 F13
theorem T7_539 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,6,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C16 : cash [(16,16,18),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C13 F14
theorem T7_540 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,6,8,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 20).trans (by decide +kernel)
theorem C17 : cash [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C13 F15
theorem T7_541 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,6,8,16,32} 16 16 22 ≤ 9 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 22).trans (by decide +kernel)
theorem C18 : cash [(16,16,22),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C11 F16
theorem T7_542 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,8,16,32} 32 6 38 ≤ 9 := (cost_basic {0,1,2,4,6,8,16,32} 32 6 38).trans (by decide +kernel)
theorem C19 : cash [(32,6,38),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C11 F17
theorem T7_544 : sieve roster 1 [(32,6,38),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,6,8,16,32} 16 16 24 ≤ 10 := (cost_basic {0,1,2,4,6,8,16,32} 16 16 24).trans (by decide +kernel)
theorem C20 : cash [(16,16,24),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C11 F18
theorem F19 : fee56 {0,1,2,4,6,8,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,6,8,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C21 : cash [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,8,16,24,32}) (by decide +kernel) C20 F19
theorem L8_90 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C21 (by decide +kernel)
theorem T7_532 : sieve roster 1 [(22,22,44),(16,6,22),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,44}) (ds:=[0,1,2,4,6,8,16,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_535 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,40}) (ds:=[0,1,2,4,6,8,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_536 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,48}) (ds:=[0,1,2,4,6,8,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_543 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_90
theorem T7_545 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,40}) (ds:=[0,1,2,4,6,8,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_546 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,48}) (ds:=[0,1,2,4,6,8,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_547 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,64}) (ds:=[0,1,2,4,6,8,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_159 : sieve roster 2 [(16,6,22),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22}) (ds:=[0,1,2,4,6,8,16,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,16,38),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_531
  · exact T7_532
theorem T6_160 : sieve roster 2 [(16,8,24),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24}) (ds:=[0,1,2,4,6,8,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,8,32),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_533
  · exact T7_534
  · exact T7_535
  · exact T7_536
theorem T6_161 : sieve roster 2 [(16,16,32),(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32}) (ds:=[0,1,2,4,6,8,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,15),(16,16,17),(16,16,18),(16,16,20),(16,16,22),(16,16,24),(32,6,38),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_537
  · exact T7_538
  · exact T7_539
  · exact T7_540
  · exact T7_541
  · exact T7_542
  · exact T7_543
  · exact T7_544
  · exact T7_545
  · exact T7_546
  · exact T7_547
theorem T5_50 : sieve roster 3 [(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16}) (ds:=[0,1,2,4,6,8,16]) (mx:=16) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,6,14),(8,8,14),(16,4,20),(16,6,22),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_156
  · exact T6_157
  · exact T6_158
  · exact T6_159
  · exact T6_160
  · exact T6_161
theorem row5_50 : sieve roster 3 [(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := T5_50
end GP50
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP57
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,8,16} 8 8 14 ≤ 7 := (cost_packed {0,1,2,4,6,8,16} 8 8 14 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,14),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,8,14,16} 16 14 30 ≤ 11 := (cost_basic {0,1,2,4,6,8,14,16} 16 14 30).trans (by decide +kernel)
theorem C2 : cash [(16,14,30),(8,8,14),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,16}) (by decide +kernel) C1 F1
theorem T7_578 : sieve roster 1 [(16,14,30),(8,8,14),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,4,6,8,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 15).trans (by decide +kernel)
theorem C4 : cash [(16,16,15),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F2
theorem T7_588 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,6,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C5 : cash [(16,16,17),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F3
theorem T7_589 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C6 : cash [(16,16,18),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F4
theorem T7_590 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,8,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 20).trans (by decide +kernel)
theorem C7 : cash [(16,16,20),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F5
theorem T7_591 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem L8_127 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem T7_577 : sieve roster 1 [(16,16,32),(8,6,14),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16,32}) (ds:=[0,1,2,4,6,8,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_579 : sieve roster 1 [(16,16,32),(8,8,14),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16,32}) (ds:=[0,1,2,4,6,8,14,16,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_580 : sieve roster 1 [(20,20,40),(16,4,20),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,20,40}) (ds:=[0,1,2,4,6,8,16,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_581 : sieve roster 1 [(22,16,38),(16,6,22),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,38}) (ds:=[0,1,2,4,6,8,16,22,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_582 : sieve roster 1 [(22,22,44),(16,6,22),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,44}) (ds:=[0,1,2,4,6,8,16,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_583 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_584 : sieve roster 1 [(24,8,32),(16,8,24),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_585 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,40}) (ds:=[0,1,2,4,6,8,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_586 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,48}) (ds:=[0,1,2,4,6,8,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_587 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_592 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,32}) (ds:=[0,1,2,4,6,8,16,22,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_593 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_127
theorem T7_594 : sieve roster 1 [(32,6,38),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,38}) (ds:=[0,1,2,4,6,8,16,32,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_595 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,40}) (ds:=[0,1,2,4,6,8,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_596 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,48}) (ds:=[0,1,2,4,6,8,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_597 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,64}) (ds:=[0,1,2,4,6,8,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_176 : sieve roster 2 [(8,6,14),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16}) (ds:=[0,1,2,4,6,8,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_577
theorem T6_177 : sieve roster 2 [(8,8,14),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16}) (ds:=[0,1,2,4,6,8,14,16]) (mx:=16) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_578
  · exact T7_579
theorem T6_178 : sieve roster 2 [(16,4,20),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,20}) (ds:=[0,1,2,4,6,8,16,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_580
theorem T6_179 : sieve roster 2 [(16,6,22),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22}) (ds:=[0,1,2,4,6,8,16,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,16,38),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_581
  · exact T7_582
theorem T6_180 : sieve roster 2 [(16,8,24),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24}) (ds:=[0,1,2,4,6,8,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,8,32),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_583
  · exact T7_584
  · exact T7_585
  · exact T7_586
theorem T6_181 : sieve roster 2 [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32}) (ds:=[0,1,2,4,6,8,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,15),(16,16,17),(16,16,18),(16,16,20),(16,16,22),(16,16,24),(32,6,38),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_587
  · exact T7_588
  · exact T7_589
  · exact T7_590
  · exact T7_591
  · exact T7_592
  · exact T7_593
  · exact T7_594
  · exact T7_595
  · exact T7_596
  · exact T7_597
theorem T5_57 : sieve roster 3 [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16}) (ds:=[0,1,2,4,6,8,16]) (mx:=16) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,6,14),(8,8,14),(16,4,20),(16,6,22),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_176
  · exact T6_177
  · exact T6_178
  · exact T6_179
  · exact T6_180
  · exact T6_181
theorem row5_57 : sieve roster 3 [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := T5_57
end GP57
end MF25.ChapterSix.Table56
end
