module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow032.lean
section
namespace MF25.ChapterSix.Table56
namespace GP113
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10} 10 4 14 ≤ 6 := (cost_basic {0,1,2,4,8,10} 10 4 14).trans (by decide +kernel)
theorem C2 : cash [(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,10,14} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,14} 10 8 18).trans (by decide +kernel)
theorem C3 : cash [(10,8,18),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,14}) (by decide +kernel) C2 F2
theorem T6_417 : sieve roster 2 [(10,8,18),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10,14} 14 4 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,14} 14 4 18).trans (by decide +kernel)
theorem C4 : cash [(14,4,18),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,14}) (by decide +kernel) C2 F3
theorem T6_419 : sieve roster 2 [(14,4,18),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,10,14} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,14} 10 10 20).trans (by decide +kernel)
theorem C5 : cash [(10,10,20),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,14}) (by decide +kernel) C2 F4
theorem F5 : fee56 {0,1,2,4,8,10,14,20} 20 14 34 ≤ 11 := (cost_basic {0,1,2,4,8,10,14,20} 20 14 34).trans (by decide +kernel)
theorem C6 : cash [(20,14,34),(10,10,20),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,20}) (by decide +kernel) C5 F5
theorem T7_1443 : sieve roster 1 [(20,14,34),(10,10,20),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,10,14} 14 8 22 ≤ 8 := (cost_basic {0,1,2,4,8,10,14} 14 8 22).trans (by decide +kernel)
theorem C7 : cash [(14,8,22),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,14}) (by decide +kernel) C2 F6
theorem F7 : fee56 {0,1,2,4,8,10,14,22} 22 14 36 ≤ 11 := (cost_basic {0,1,2,4,8,10,14,22} 22 14 36).trans (by decide +kernel)
theorem C8 : cash [(22,14,36),(14,8,22),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,22}) (by decide +kernel) C7 F7
theorem T7_1446 : sieve roster 1 [(22,14,36),(14,8,22),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,10,14} 14 10 24 ≤ 9 := (cost_basic {0,1,2,4,8,10,14} 14 10 24).trans (by decide +kernel)
theorem C9 : cash [(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,14}) (by decide +kernel) C2 F8
theorem F9 : fee56 {0,1,2,4,8,10,14,24} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,8,10,14,24} 14 14 28).trans (by decide +kernel)
theorem C10 : cash [(14,14,28),(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,24}) (by decide +kernel) C9 F9
theorem T7_1448 : sieve roster 1 [(14,14,28),(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,10,14,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,8,10,14,24} 24 10 34).trans (by decide +kernel)
theorem C11 : cash [(24,10,34),(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,24}) (by decide +kernel) C9 F10
theorem T7_1449 : sieve roster 1 [(24,10,34),(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,10,14} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,8,10,14} 14 14 28).trans (by decide +kernel)
theorem C12 : cash [(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,14}) (by decide +kernel) C2 F11
theorem F12 : fee56 {0,1,2,4,8,10,14,28} 14 10 24 ≤ 9 := (cost_basic {0,1,2,4,8,10,14,28} 14 10 24).trans (by decide +kernel)
theorem C13 : cash [(14,10,24),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C12 F12
theorem T7_1452 : sieve roster 1 [(14,10,24),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem C14 : cash [(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F13 : fee56 {0,1,2,4,8,10,14,28} 14 14 16 ≤ 7 := (cost_forced {0,1,2,4,8,10,14,28} 14 14 16).trans (by decide +kernel)
theorem C15 : cash [(14,14,16),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C14 F13
theorem T7_1453 : sieve roster 1 [(14,14,16),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,10,14,28} 14 14 17 ≤ 7 := (cost_forced {0,1,2,4,8,10,14,28} 14 14 17).trans (by decide +kernel)
theorem C16 : cash [(14,14,17),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C14 F14
theorem T7_1454 : sieve roster 1 [(14,14,17),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,10,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,8,10,14,28} 14 14 18).trans (by decide +kernel)
theorem C17 : cash [(14,14,18),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C14 F15
theorem T7_1455 : sieve roster 1 [(14,14,18),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,10,14,28} 14 14 19 ≤ 8 := (cost_forced {0,1,2,4,8,10,14,28} 14 14 19).trans (by decide +kernel)
theorem C18 : cash [(14,14,19),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C14 F16
theorem T7_1456 : sieve roster 1 [(14,14,19),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,10,14,28} 14 14 20 ≤ 8 := (cost_forced {0,1,2,4,8,10,14,28} 14 14 20).trans (by decide +kernel)
theorem C19 : cash [(14,14,20),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C14 F17
theorem T7_1457 : sieve roster 1 [(14,14,20),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,10,14,28} 14 14 22 ≤ 9 := (cost_forced {0,1,2,4,8,10,14,28} 14 14 22).trans (by decide +kernel)
theorem C20 : cash [(14,14,22),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C12 F18
theorem T7_1458 : sieve roster 1 [(14,14,22),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,10,14,28} 28 8 36 ≤ 9 := (cost_basic {0,1,2,4,8,10,14,28} 28 8 36).trans (by decide +kernel)
theorem C21 : cash [(28,8,36),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C12 F19
theorem T7_1460 : sieve roster 1 [(28,8,36),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem L8_333 : sieve roster 0 [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_334 : sieve roster 0 [(28,28,56),(28,14,42),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F20 : fee56 {0,1,2,4,8,10,14,28} 28 14 42 ≤ 11 := (cost_basic {0,1,2,4,8,10,14,28} 28 14 42).trans (by decide +kernel)
theorem C22 : cash [(28,14,42),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,10,14,28}) (by decide +kernel) C12 F20
theorem F21 : fee56 {0,1,2,4,8,10,14,28,42} 42 14 56 ≤ 12 := (cost_basic {0,1,2,4,8,10,14,28,42} 42 14 56).trans (by decide +kernel)
theorem C23 : cash [(42,14,56),(28,14,42),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,14,28,42}) (by decide +kernel) C22 F21
theorem L8_335 : sieve roster 0 [(42,14,56),(28,14,42),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C23 (by decide +kernel)
theorem L8_336 : sieve roster 0 [(28,14,42),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_337 : sieve roster 0 [(28,28,18),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_338 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_339 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_340 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_341 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_342 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_343 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_344 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_345 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_346 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_347 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_348 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_349 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_350 : sieve roster 0 [(28,28,36),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_351 : sieve roster 0 [(28,28,38),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_352 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1444 : sieve roster 1 [(20,20,40),(10,10,20),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,20,40}) (ds:=[0,1,2,4,8,10,14,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1447 : sieve roster 1 [(22,22,44),(14,8,22),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,22,44}) (ds:=[0,1,2,4,8,10,14,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1450 : sieve roster 1 [(24,14,38),(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,24,38}) (ds:=[0,1,2,4,8,10,14,24,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1451 : sieve roster 1 [(24,24,48),(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,24,48}) (ds:=[0,1,2,4,8,10,14,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1459 : sieve roster 1 [(14,14,24),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,24,28}) (ds:=[0,1,2,4,8,10,14,24,28]) (mx:=28) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_333
theorem T7_1461 : sieve roster 1 [(28,10,38),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,28,38}) (ds:=[0,1,2,4,8,10,14,28,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1462 : sieve roster 1 [(28,14,42),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,28,42}) (ds:=[0,1,2,4,8,10,14,28,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(42,14,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_334
  · exact L8_335
theorem T7_1463 : sieve roster 1 [(28,28,56),(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,28,56}) (ds:=[0,1,2,4,8,10,14,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,14,42),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,36),(28,28,38),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_336
  · exact L8_337
  · exact L8_338
  · exact L8_339
  · exact L8_340
  · exact L8_341
  · exact L8_342
  · exact L8_343
  · exact L8_344
  · exact L8_345
  · exact L8_346
  · exact L8_347
  · exact L8_348
  · exact L8_349
  · exact L8_350
  · exact L8_351
  · exact L8_352
theorem T6_418 : sieve roster 2 [(10,10,20),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,20}) (ds:=[0,1,2,4,8,10,14,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1443
  · exact T7_1444
theorem T6_420 : sieve roster 2 [(14,8,22),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,22}) (ds:=[0,1,2,4,8,10,14,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,14,36),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1446
  · exact T7_1447
theorem T6_421 : sieve roster 2 [(14,10,24),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,24}) (ds:=[0,1,2,4,8,10,14,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(24,10,34),(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1448
  · exact T7_1449
  · exact T7_1450
  · exact T7_1451
theorem T6_422 : sieve roster 2 [(14,14,28),(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,28}) (ds:=[0,1,2,4,8,10,14,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,10,24),(14,14,16),(14,14,17),(14,14,18),(14,14,19),(14,14,20),(14,14,22),(14,14,24),(28,8,36),(28,10,38),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1452
  · exact T7_1453
  · exact T7_1454
  · exact T7_1455
  · exact T7_1456
  · exact T7_1457
  · exact T7_1458
  · exact T7_1459
  · exact T7_1460
  · exact T7_1461
  · exact T7_1462
  · exact T7_1463
theorem T5_113 : sieve roster 3 [(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14}) (ds:=[0,1,2,4,8,10,14]) (mx:=14) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,8,18),(10,10,20),(14,4,18),(14,8,22),(14,10,24),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_417
  · exact T6_418
  · exact T6_419
  · exact T6_420
  · exact T6_421
  · exact T6_422
theorem row5_113 : sieve roster 3 [(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_113
end GP113
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP76
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,12} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,6,12} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,12,14} 12 6 18 ≤ 7 := (cost_basic {0,1,2,4,6,12,14} 12 6 18).trans (by decide +kernel)
theorem C2 : cash [(12,6,18),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C1 F1
theorem T6_255 : sieve roster 2 [(12,6,18),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,4,6} 6 6 12 ≤ 5 := (cost_packed {0,1,2,4,6} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C3 F2
theorem C5 : cash [(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C4 F0
theorem F3 : fee56 {0,1,2,4,6,12,14} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,14} 12 12 24).trans (by decide +kernel)
theorem C6 : cash [(12,12,24),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C5 F3
theorem T6_256 : sieve roster 2 [(12,12,24),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,12,14} 14 4 18 ≤ 7 := (cost_basic {0,1,2,4,6,12,14} 14 4 18).trans (by decide +kernel)
theorem C7 : cash [(14,4,18),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C1 F4
theorem T6_257 : sieve roster 2 [(14,4,18),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,12,14} 14 6 20 ≤ 8 := (cost_basic {0,1,2,4,6,12,14} 14 6 20).trans (by decide +kernel)
theorem C8 : cash [(14,6,20),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C5 F5
theorem T6_258 : sieve roster 2 [(14,6,20),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,12,14} 14 12 26 ≤ 9 := (cost_basic {0,1,2,4,6,12,14} 14 12 26).trans (by decide +kernel)
theorem C9 : cash [(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C1 F6
theorem F7 : fee56 {0,1,2,4,6,12,14,26} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,26} 14 14 28).trans (by decide +kernel)
theorem C10 : cash [(14,14,28),(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,26}) (by decide +kernel) C9 F7
theorem T7_829 : sieve roster 1 [(14,14,28),(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,6,12,14,26} 26 12 38 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,26} 26 12 38).trans (by decide +kernel)
theorem C11 : cash [(26,12,38),(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,26}) (by decide +kernel) C9 F8
theorem T7_830 : sieve roster 1 [(26,12,38),(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem C12 : cash [(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C5 F6
theorem F9 : fee56 {0,1,2,4,6,12,14,26} 26 14 40 ≤ 11 := (cost_basic {0,1,2,4,6,12,14,26} 26 14 40).trans (by decide +kernel)
theorem C13 : cash [(26,14,40),(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,26}) (by decide +kernel) C12 F9
theorem T7_831 : sieve roster 1 [(26,14,40),(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,6,12,14} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,12,14} 14 14 28).trans (by decide +kernel)
theorem C14 : cash [(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,6,12,14,28} 14 12 26 ≤ 9 := (cost_basic {0,1,2,4,6,12,14,28} 14 12 26).trans (by decide +kernel)
theorem C15 : cash [(14,12,26),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F11
theorem T7_833 : sieve roster 1 [(14,12,26),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem C16 : cash [(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,6,12,14,28} 14 14 16 ≤ 7 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 16).trans (by decide +kernel)
theorem C17 : cash [(14,14,16),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C16 F12
theorem T7_834 : sieve roster 1 [(14,14,16),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,6,12,14,28} 14 14 17 ≤ 7 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 17).trans (by decide +kernel)
theorem C18 : cash [(14,14,17),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C16 F13
theorem T7_835 : sieve roster 1 [(14,14,17),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,6,12,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 18).trans (by decide +kernel)
theorem C19 : cash [(14,14,18),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C16 F14
theorem T7_836 : sieve roster 1 [(14,14,18),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,6,12,14,28} 14 14 19 ≤ 8 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 19).trans (by decide +kernel)
theorem C20 : cash [(14,14,19),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C16 F15
theorem T7_837 : sieve roster 1 [(14,14,19),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,6,12,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 20).trans (by decide +kernel)
theorem C21 : cash [(14,14,20),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F16
theorem T7_838 : sieve roster 1 [(14,14,20),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,12,14,28} 14 14 21 ≤ 9 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 21).trans (by decide +kernel)
theorem C22 : cash [(14,14,21),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F17
theorem T7_839 : sieve roster 1 [(14,14,21),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,6,12,14,28} 14 14 22 ≤ 9 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 22).trans (by decide +kernel)
theorem C23 : cash [(14,14,22),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F18
theorem T7_840 : sieve roster 1 [(14,14,22),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,6,12,14,28} 14 14 23 ≤ 9 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 23).trans (by decide +kernel)
theorem C24 : cash [(14,14,23),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F19
theorem T7_841 : sieve roster 1 [(14,14,23),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,6,12,14,28} 14 14 24 ≤ 9 := (cost_forced {0,1,2,4,6,12,14,28} 14 14 24).trans (by decide +kernel)
theorem C25 : cash [(14,14,24),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F20
theorem T7_842 : sieve roster 1 [(14,14,24),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem C26 : cash [(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,14}) (by decide +kernel) C5 F10
theorem F21 : fee56 {0,1,2,4,6,12,14,28} 14 14 26 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,28} 14 14 26).trans (by decide +kernel)
theorem C27 : cash [(14,14,26),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C26 F21
theorem T7_843 : sieve roster 1 [(14,14,26),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,6,12,14,28} 28 6 34 ≤ 9 := (cost_basic {0,1,2,4,6,12,14,28} 28 6 34).trans (by decide +kernel)
theorem C28 : cash [(28,6,34),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F22
theorem T7_844 : sieve roster 1 [(28,6,34),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,6,12,14,28} 28 12 40 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,28} 28 12 40).trans (by decide +kernel)
theorem C29 : cash [(28,12,40),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C26 F23
theorem T7_845 : sieve roster 1 [(28,12,40),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem L8_183 : sieve roster 0 [(28,28,56),(28,14,42),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F24 : fee56 {0,1,2,4,6,12,14,28} 28 14 42 ≤ 11 := (cost_basic {0,1,2,4,6,12,14,28} 28 14 42).trans (by decide +kernel)
theorem C30 : cash [(28,14,42),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,14,28}) (by decide +kernel) C14 F24
theorem F25 : fee56 {0,1,2,4,6,12,14,28,42} 42 14 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,14,28,42} 42 14 56).trans (by decide +kernel)
theorem C31 : cash [(42,14,56),(28,14,42),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,14,28,42}) (by decide +kernel) C30 F25
theorem L8_184 : sieve roster 0 [(42,14,56),(28,14,42),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C31 (by decide +kernel)
theorem L8_185 : sieve roster 0 [(28,14,42),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_186 : sieve roster 0 [(28,28,18),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_187 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_188 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_189 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_190 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_191 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_192 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_193 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_194 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_195 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_196 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_197 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_198 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_199 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_200 : sieve roster 0 [(28,28,40),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_201 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_832 : sieve roster 1 [(26,26,52),(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,26,52}) (ds:=[0,1,2,4,6,12,14,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_846 : sieve roster 1 [(28,14,42),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,28,42}) (ds:=[0,1,2,4,6,12,14,28,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(42,14,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_183
  · exact L8_184
theorem T7_847 : sieve roster 1 [(28,28,56),(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,28,56}) (ds:=[0,1,2,4,6,12,14,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,14,42),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,40),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_185
  · exact L8_186
  · exact L8_187
  · exact L8_188
  · exact L8_189
  · exact L8_190
  · exact L8_191
  · exact L8_192
  · exact L8_193
  · exact L8_194
  · exact L8_195
  · exact L8_196
  · exact L8_197
  · exact L8_198
  · exact L8_199
  · exact L8_200
  · exact L8_201
theorem T6_259 : sieve roster 2 [(14,12,26),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,26}) (ds:=[0,1,2,4,6,12,14,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(26,12,38),(26,14,40),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_829
  · exact T7_830
  · exact T7_831
  · exact T7_832
theorem T6_260 : sieve roster 2 [(14,14,28),(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,28}) (ds:=[0,1,2,4,6,12,14,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,12,26),(14,14,16),(14,14,17),(14,14,18),(14,14,19),(14,14,20),(14,14,21),(14,14,22),(14,14,23),(14,14,24),(14,14,26),(28,6,34),(28,12,40),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_833
  · exact T7_834
  · exact T7_835
  · exact T7_836
  · exact T7_837
  · exact T7_838
  · exact T7_839
  · exact T7_840
  · exact T7_841
  · exact T7_842
  · exact T7_843
  · exact T7_844
  · exact T7_845
  · exact T7_846
  · exact T7_847
theorem T5_76 : sieve roster 3 [(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14}) (ds:=[0,1,2,4,6,12,14]) (mx:=14) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,6,18),(12,12,24),(14,4,18),(14,6,20),(14,12,26),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_255
  · exact T6_256
  · exact T6_257
  · exact T6_258
  · exact T6_259
  · exact T6_260
theorem row5_76 : sieve roster 3 [(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_76
end GP76
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP128
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,8,12} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,12,14} 12 8 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,14} 12 8 20).trans (by decide +kernel)
theorem C2 : cash [(12,8,20),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,14}) (by decide +kernel) C1 F1
theorem T6_503 : sieve roster 2 [(12,8,20),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,14} 14 4 18 ≤ 7 := (cost_basic {0,1,2,4,8,12,14} 14 4 18).trans (by decide +kernel)
theorem C3 : cash [(14,4,18),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,14}) (by decide +kernel) C1 F2
theorem T6_505 : sieve roster 2 [(14,4,18),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,12,14} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,14} 12 12 24).trans (by decide +kernel)
theorem C4 : cash [(12,12,24),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,14}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,12,14,24} 24 14 38 ≤ 11 := (cost_basic {0,1,2,4,8,12,14,24} 24 14 38).trans (by decide +kernel)
theorem C5 : cash [(24,14,38),(12,12,24),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,24}) (by decide +kernel) C4 F4
theorem T7_1746 : sieve roster 1 [(24,14,38),(12,12,24),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,12,14} 14 8 22 ≤ 8 := (cost_basic {0,1,2,4,8,12,14} 14 8 22).trans (by decide +kernel)
theorem C6 : cash [(14,8,22),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,14}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,12,14,22} 22 14 36 ≤ 11 := (cost_basic {0,1,2,4,8,12,14,22} 22 14 36).trans (by decide +kernel)
theorem C7 : cash [(22,14,36),(14,8,22),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,22}) (by decide +kernel) C6 F6
theorem T7_1749 : sieve roster 1 [(22,14,36),(14,8,22),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,12,14} 14 12 26 ≤ 9 := (cost_basic {0,1,2,4,8,12,14} 14 12 26).trans (by decide +kernel)
theorem C8 : cash [(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,14}) (by decide +kernel) C1 F7
theorem F8 : fee56 {0,1,2,4,8,12,14,26} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,8,12,14,26} 14 14 28).trans (by decide +kernel)
theorem C9 : cash [(14,14,28),(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,26}) (by decide +kernel) C8 F8
theorem T7_1751 : sieve roster 1 [(14,14,28),(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,14,26} 26 12 38 ≤ 10 := (cost_basic {0,1,2,4,8,12,14,26} 26 12 38).trans (by decide +kernel)
theorem C10 : cash [(26,12,38),(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,26}) (by decide +kernel) C8 F9
theorem T7_1752 : sieve roster 1 [(26,12,38),(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,14} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,8,12,14} 14 14 28).trans (by decide +kernel)
theorem C11 : cash [(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,14}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,8,12,14,28} 14 12 26 ≤ 9 := (cost_basic {0,1,2,4,8,12,14,28} 14 12 26).trans (by decide +kernel)
theorem C12 : cash [(14,12,26),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C11 F11
theorem T7_1755 : sieve roster 1 [(14,12,26),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,8,12,14,28} 14 14 16 ≤ 7 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 16).trans (by decide +kernel)
theorem C14 : cash [(14,14,16),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C13 F12
theorem T7_1756 : sieve roster 1 [(14,14,16),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,12,14,28} 14 14 17 ≤ 7 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 17).trans (by decide +kernel)
theorem C15 : cash [(14,14,17),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C13 F13
theorem T7_1757 : sieve roster 1 [(14,14,17),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,12,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 18).trans (by decide +kernel)
theorem C16 : cash [(14,14,18),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C13 F14
theorem T7_1758 : sieve roster 1 [(14,14,18),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,12,14,28} 14 14 19 ≤ 8 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 19).trans (by decide +kernel)
theorem C17 : cash [(14,14,19),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C13 F15
theorem T7_1759 : sieve roster 1 [(14,14,19),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,12,14,28} 14 14 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 20).trans (by decide +kernel)
theorem C18 : cash [(14,14,20),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C13 F16
theorem T7_1760 : sieve roster 1 [(14,14,20),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,12,14,28} 14 14 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 21).trans (by decide +kernel)
theorem C19 : cash [(14,14,21),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C13 F17
theorem T7_1761 : sieve roster 1 [(14,14,21),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,12,14,28} 14 14 22 ≤ 9 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 22).trans (by decide +kernel)
theorem C20 : cash [(14,14,22),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C11 F18
theorem T7_1762 : sieve roster 1 [(14,14,22),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,12,14,28} 14 14 23 ≤ 9 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 23).trans (by decide +kernel)
theorem C21 : cash [(14,14,23),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C11 F19
theorem T7_1763 : sieve roster 1 [(14,14,23),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,12,14,28} 14 14 24 ≤ 9 := (cost_forced {0,1,2,4,8,12,14,28} 14 14 24).trans (by decide +kernel)
theorem C22 : cash [(14,14,24),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C11 F20
theorem T7_1764 : sieve roster 1 [(14,14,24),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,12,14,28} 28 8 36 ≤ 9 := (cost_basic {0,1,2,4,8,12,14,28} 28 8 36).trans (by decide +kernel)
theorem C23 : cash [(28,8,36),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C11 F21
theorem T7_1766 : sieve roster 1 [(28,8,36),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem L8_474 : sieve roster 0 [(28,28,56),(14,14,26),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_475 : sieve roster 0 [(28,28,56),(28,14,42),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F22 : fee56 {0,1,2,4,8,12,14,28} 28 14 42 ≤ 11 := (cost_basic {0,1,2,4,8,12,14,28} 28 14 42).trans (by decide +kernel)
theorem C24 : cash [(28,14,42),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,14,28}) (by decide +kernel) C11 F22
theorem F23 : fee56 {0,1,2,4,8,12,14,28,42} 42 14 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,14,28,42} 42 14 56).trans (by decide +kernel)
theorem C25 : cash [(42,14,56),(28,14,42),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,14,28,42}) (by decide +kernel) C24 F23
theorem L8_476 : sieve roster 0 [(42,14,56),(28,14,42),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C25 (by decide +kernel)
theorem L8_477 : sieve roster 0 [(28,14,42),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_478 : sieve roster 0 [(28,28,18),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_479 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_480 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_481 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_482 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_483 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_484 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_485 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_486 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_487 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_488 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_489 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_490 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_491 : sieve roster 0 [(28,28,36),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_492 : sieve roster 0 [(28,28,40),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_493 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1747 : sieve roster 1 [(24,24,48),(12,12,24),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24,48}) (ds:=[0,1,2,4,8,12,14,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1750 : sieve roster 1 [(22,22,44),(14,8,22),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,22,44}) (ds:=[0,1,2,4,8,12,14,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1753 : sieve roster 1 [(26,14,40),(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,26,40}) (ds:=[0,1,2,4,8,12,14,26,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1754 : sieve roster 1 [(26,26,52),(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,26,52}) (ds:=[0,1,2,4,8,12,14,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1765 : sieve roster 1 [(14,14,26),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,26,28}) (ds:=[0,1,2,4,8,12,14,26,28]) (mx:=28) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_474
theorem T7_1767 : sieve roster 1 [(28,12,40),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,28,40}) (ds:=[0,1,2,4,8,12,14,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1768 : sieve roster 1 [(28,14,42),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,28,42}) (ds:=[0,1,2,4,8,12,14,28,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(42,14,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_475
  · exact L8_476
theorem T7_1769 : sieve roster 1 [(28,28,56),(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,28,56}) (ds:=[0,1,2,4,8,12,14,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,14,42),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,36),(28,28,40),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_477
  · exact L8_478
  · exact L8_479
  · exact L8_480
  · exact L8_481
  · exact L8_482
  · exact L8_483
  · exact L8_484
  · exact L8_485
  · exact L8_486
  · exact L8_487
  · exact L8_488
  · exact L8_489
  · exact L8_490
  · exact L8_491
  · exact L8_492
  · exact L8_493
theorem T6_504 : sieve roster 2 [(12,12,24),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,24}) (ds:=[0,1,2,4,8,12,14,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1746
  · exact T7_1747
theorem T6_506 : sieve roster 2 [(14,8,22),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,22}) (ds:=[0,1,2,4,8,12,14,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,14,36),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1749
  · exact T7_1750
theorem T6_507 : sieve roster 2 [(14,12,26),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,26}) (ds:=[0,1,2,4,8,12,14,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(26,12,38),(26,14,40),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1751
  · exact T7_1752
  · exact T7_1753
  · exact T7_1754
theorem T6_508 : sieve roster 2 [(14,14,28),(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,28}) (ds:=[0,1,2,4,8,12,14,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,12,26),(14,14,16),(14,14,17),(14,14,18),(14,14,19),(14,14,20),(14,14,21),(14,14,22),(14,14,23),(14,14,24),(14,14,26),(28,8,36),(28,12,40),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1755
  · exact T7_1756
  · exact T7_1757
  · exact T7_1758
  · exact T7_1759
  · exact T7_1760
  · exact T7_1761
  · exact T7_1762
  · exact T7_1763
  · exact T7_1764
  · exact T7_1765
  · exact T7_1766
  · exact T7_1767
  · exact T7_1768
  · exact T7_1769
theorem T5_128 : sieve roster 3 [(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14}) (ds:=[0,1,2,4,8,12,14]) (mx:=14) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,8,20),(12,12,24),(14,4,18),(14,8,22),(14,12,26),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_503
  · exact T6_504
  · exact T6_505
  · exact T6_506
  · exact T6_507
  · exact T6_508
theorem row5_128 : sieve roster 3 [(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_128
end GP128
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP104
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 1 9 ≤ 2 := (cost_cut {0,1,2,4,8} 8 1 9 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 6 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,9} 9 9 18 ≤ 8 := (cost_basic {0,1,2,4,8,9} 9 9 18).trans (by decide +kernel)
theorem C2 : cash [(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,4,8,9}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,9,18} 8 8 16 ≤ 6 := (cost_basic {0,1,2,4,8,9,18} 8 8 16).trans (by decide +kernel)
theorem C3 : cash [(8,8,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F2
theorem T6_382 : sieve roster 2 [(8,8,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,9,18} 9 4 13 ≤ 6 := (cost_basic {0,1,2,4,8,9,18} 9 4 13).trans (by decide +kernel)
theorem C4 : cash [(9,4,13),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F3
theorem T6_383 : sieve roster 2 [(9,4,13),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,9,18} 9 9 12 ≤ 6 := (cost_basic {0,1,2,4,8,9,18} 9 9 12).trans (by decide +kernel)
theorem C5 : cash [(9,9,12),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F4
theorem T6_385 : sieve roster 2 [(9,9,12),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem B0 : gpK [(9,9,14),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 9 9 14 [(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_387 : sieve roster 2 [(9,9,14),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem B1 : gpK [(9,9,15),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 9 9 15 [(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_388 : sieve roster 2 [(9,9,15),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B1
theorem C6 : cash [(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F5 : fee56 {0,1,2,4,8,9,18} 18 2 20 ≤ 5 := (cost_cut {0,1,2,4,8,9,18} 18 2 20 4 (by decide +kernel)).trans (by decide +kernel)
theorem C7 : cash [(18,2,20),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C6 F5
theorem T6_391 : sieve roster 2 [(18,2,20),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,9,18} 9 8 17 ≤ 7 := (cost_basic {0,1,2,4,8,9,18} 9 8 17).trans (by decide +kernel)
theorem C8 : cash [(9,8,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F6
theorem F7 : fee56 {0,1,2,4,8,9,17,18} 18 17 35 ≤ 11 := (cost_basic {0,1,2,4,8,9,17,18} 18 17 35).trans (by decide +kernel)
theorem C9 : cash [(18,17,35),(9,8,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,18}) (by decide +kernel) C8 F7
theorem T7_1348 : sieve roster 1 [(18,17,35),(9,8,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,9,18} 9 9 13 ≤ 7 := (cost_basic {0,1,2,4,8,9,18} 9 9 13).trans (by decide +kernel)
theorem C10 : cash [(9,9,13),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F8
theorem F9 : fee56 {0,1,2,4,8,9,13,18} 18 13 31 ≤ 11 := (cost_basic {0,1,2,4,8,9,13,18} 18 13 31).trans (by decide +kernel)
theorem C11 : cash [(18,13,31),(9,9,13),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,13,18}) (by decide +kernel) C10 F9
theorem T7_1351 : sieve roster 1 [(18,13,31),(9,9,13),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,9,18} 9 9 16 ≤ 7 := (cost_forced {0,1,2,4,8,9,18} 9 9 16).trans (by decide +kernel)
theorem C12 : cash [(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C6 F10
theorem F11 : fee56 {0,1,2,4,8,9,16,18} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,9,16,18} 16 16 32).trans (by decide +kernel)
theorem C13 : cash [(16,16,32),(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,18}) (by decide +kernel) C12 F11
theorem T7_1359 : sieve roster 1 [(16,16,32),(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem C14 : cash [(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F10
theorem F12 : fee56 {0,1,2,4,8,9,16,18} 18 16 34 ≤ 11 := (cost_basic {0,1,2,4,8,9,16,18} 18 16 34).trans (by decide +kernel)
theorem C15 : cash [(18,16,34),(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,18}) (by decide +kernel) C14 F12
theorem T7_1360 : sieve roster 1 [(18,16,34),(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,9,18} 9 9 17 ≤ 8 := (cost_basic {0,1,2,4,8,9,18} 9 9 17).trans (by decide +kernel)
theorem C16 : cash [(9,9,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F13
theorem F14 : fee56 {0,1,2,4,8,9,17,18} 17 17 34 ≤ 10 := (cost_basic {0,1,2,4,8,9,17,18} 17 17 34).trans (by decide +kernel)
theorem C17 : cash [(17,17,34),(9,9,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,18}) (by decide +kernel) C16 F14
theorem T7_1362 : sieve roster 1 [(17,17,34),(9,9,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,9,18} 18 4 22 ≤ 7 := (cost_basic {0,1,2,4,8,9,18} 18 4 22).trans (by decide +kernel)
theorem C18 : cash [(18,4,22),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F15
theorem F16 : fee56 {0,1,2,4,8,9,18,22} 22 18 40 ≤ 11 := (cost_basic {0,1,2,4,8,9,18,22} 22 18 40).trans (by decide +kernel)
theorem C19 : cash [(22,18,40),(18,4,22),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,22}) (by decide +kernel) C18 F16
theorem T7_1366 : sieve roster 1 [(22,18,40),(18,4,22),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,9,18} 18 8 26 ≤ 8 := (cost_basic {0,1,2,4,8,9,18} 18 8 26).trans (by decide +kernel)
theorem C20 : cash [(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F17
theorem F18 : fee56 {0,1,2,4,8,9,18,26} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,9,18,26} 18 18 36).trans (by decide +kernel)
theorem C21 : cash [(18,18,36),(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,26}) (by decide +kernel) C20 F18
theorem T7_1368 : sieve roster 1 [(18,18,36),(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,9,18,26} 26 9 35 ≤ 10 := (cost_basic {0,1,2,4,8,9,18,26} 26 9 35).trans (by decide +kernel)
theorem C22 : cash [(26,9,35),(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,26}) (by decide +kernel) C20 F19
theorem T7_1369 : sieve roster 1 [(26,9,35),(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,9,18} 18 9 27 ≤ 9 := (cost_basic {0,1,2,4,8,9,18} 18 9 27).trans (by decide +kernel)
theorem C23 : cash [(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F20
theorem F21 : fee56 {0,1,2,4,8,9,18,27} 27 8 35 ≤ 9 := (cost_basic {0,1,2,4,8,9,18,27} 27 8 35).trans (by decide +kernel)
theorem C24 : cash [(27,8,35),(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,27}) (by decide +kernel) C23 F21
theorem T7_1373 : sieve roster 1 [(27,8,35),(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem C25 : cash [(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F22 : fee56 {0,1,2,4,8,9,18,36} 9 9 14 ≤ 7 := (cost_forced {0,1,2,4,8,9,18,36} 9 9 14).trans (by decide +kernel)
theorem C26 : cash [(9,9,14),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F22
theorem T7_1377 : sieve roster 1 [(9,9,14),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,9,18,36} 9 9 15 ≤ 7 := (cost_forced {0,1,2,4,8,9,18,36} 9 9 15).trans (by decide +kernel)
theorem C27 : cash [(9,9,15),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F23
theorem T7_1378 : sieve roster 1 [(9,9,15),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,9,18,36} 9 9 16 ≤ 7 := (cost_forced {0,1,2,4,8,9,18,36} 9 9 16).trans (by decide +kernel)
theorem C28 : cash [(9,9,16),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F24
theorem T7_1379 : sieve roster 1 [(9,9,16),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,9,18} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,9,18} 18 18 36).trans (by decide +kernel)
theorem C29 : cash [(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,9,18}) (by decide +kernel) C2 F25
theorem F26 : fee56 {0,1,2,4,8,9,18,36} 9 9 17 ≤ 8 := (cost_basic {0,1,2,4,8,9,18,36} 9 9 17).trans (by decide +kernel)
theorem C30 : cash [(9,9,17),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C29 F26
theorem T7_1380 : sieve roster 1 [(9,9,17),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,9,18,36} 18 8 26 ≤ 8 := (cost_basic {0,1,2,4,8,9,18,36} 18 8 26).trans (by decide +kernel)
theorem C31 : cash [(18,8,26),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C29 F27
theorem T7_1381 : sieve roster 1 [(18,8,26),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,9,18,36} 18 18 14 ≤ 5 := (cost_forced {0,1,2,4,8,9,18,36} 18 18 14).trans (by decide +kernel)
theorem C32 : cash [(18,18,14),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F28
theorem T7_1383 : sieve roster 1 [(18,18,14),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,9,18,36} 18 18 15 ≤ 5 := (cost_forced {0,1,2,4,8,9,18,36} 18 18 15).trans (by decide +kernel)
theorem C33 : cash [(18,18,15),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F29
theorem T7_1384 : sieve roster 1 [(18,18,15),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,9,18,36} 18 18 16 ≤ 5 := (cost_forced {0,1,2,4,8,9,18,36} 18 18 16).trans (by decide +kernel)
theorem C34 : cash [(18,18,16),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F30
theorem T7_1385 : sieve roster 1 [(18,18,16),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,8,9,18,36} 18 18 17 ≤ 5 := (cost_forced {0,1,2,4,8,9,18,36} 18 18 17).trans (by decide +kernel)
theorem C35 : cash [(18,18,17),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F31
theorem T7_1386 : sieve roster 1 [(18,18,17),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,9,18,36} 18 18 19 ≤ 6 := (cost_forced {0,1,2,4,8,9,18,36} 18 18 19).trans (by decide +kernel)
theorem C36 : cash [(18,18,19),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F32
theorem T7_1387 : sieve roster 1 [(18,18,19),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,9,18,36} 18 18 20 ≤ 7 := (cost_forced {0,1,2,4,8,9,18,36} 18 18 20).trans (by decide +kernel)
theorem C37 : cash [(18,18,20),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C25 F33
theorem T7_1388 : sieve roster 1 [(18,18,20),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,9,18,36} 18 18 22 ≤ 8 := (cost_forced {0,1,2,4,8,9,18,36} 18 18 22).trans (by decide +kernel)
theorem C38 : cash [(18,18,22),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C29 F34
theorem T7_1389 : sieve roster 1 [(18,18,22),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,9,18,36} 36 4 40 ≤ 8 := (cost_basic {0,1,2,4,8,9,18,36} 36 4 40).trans (by decide +kernel)
theorem C39 : cash [(36,4,40),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,18,36}) (by decide +kernel) C29 F35
theorem T7_1392 : sieve roster 1 [(36,4,40),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem T7_1349 : sieve roster 1 [(18,18,36),(9,8,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,18,36}) (ds:=[0,1,2,4,8,9,17,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1352 : sieve roster 1 [(18,18,36),(9,9,13),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13,18,36}) (ds:=[0,1,2,4,8,9,13,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1361 : sieve roster 1 [(18,18,36),(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,18,36}) (ds:=[0,1,2,4,8,9,16,18,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1363 : sieve roster 1 [(18,17,35),(9,9,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,18,35}) (ds:=[0,1,2,4,8,9,17,18,35]) (mx:=35) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1364 : sieve roster 1 [(18,18,36),(9,9,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,18,36}) (ds:=[0,1,2,4,8,9,17,18,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1367 : sieve roster 1 [(22,22,44),(18,4,22),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,22,44}) (ds:=[0,1,2,4,8,9,18,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1370 : sieve roster 1 [(26,18,44),(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,26,44}) (ds:=[0,1,2,4,8,9,18,26,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1371 : sieve roster 1 [(26,26,52),(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,26,52}) (ds:=[0,1,2,4,8,9,18,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1372 : sieve roster 1 [(18,18,36),(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,27,36}) (ds:=[0,1,2,4,8,9,18,27,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1374 : sieve roster 1 [(27,9,36),(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,27,36}) (ds:=[0,1,2,4,8,9,18,27,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1375 : sieve roster 1 [(27,18,45),(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,27,45}) (ds:=[0,1,2,4,8,9,18,27,45]) (mx:=45) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1376 : sieve roster 1 [(27,27,54),(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,27,54}) (ds:=[0,1,2,4,8,9,18,27,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1382 : sieve roster 1 [(18,9,27),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,27,36}) (ds:=[0,1,2,4,8,9,18,27,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1390 : sieve roster 1 [(18,18,26),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,26,36}) (ds:=[0,1,2,4,8,9,18,26,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1391 : sieve roster 1 [(18,18,27),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,27,36}) (ds:=[0,1,2,4,8,9,18,27,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1393 : sieve roster 1 [(36,8,44),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,36,44}) (ds:=[0,1,2,4,8,9,18,36,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1394 : sieve roster 1 [(36,9,45),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,36,45}) (ds:=[0,1,2,4,8,9,18,36,45]) (mx:=45) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1395 : sieve roster 1 [(36,18,54),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,36,54}) (ds:=[0,1,2,4,8,9,18,36,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1396 : sieve roster 1 [(36,36,72),(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,36,72}) (ds:=[0,1,2,4,8,9,18,36,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_384 : sieve roster 2 [(9,8,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,18}) (ds:=[0,1,2,4,8,9,17,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,17,35),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1348
  · exact T7_1349
theorem T6_386 : sieve roster 2 [(9,9,13),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13,18}) (ds:=[0,1,2,4,8,9,13,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,13,31),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1351
  · exact T7_1352
theorem T6_389 : sieve roster 2 [(9,9,16),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,18}) (ds:=[0,1,2,4,8,9,16,18]) (mx:=18) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1359
  · exact T7_1360
  · exact T7_1361
theorem T6_390 : sieve roster 2 [(9,9,17),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,18}) (ds:=[0,1,2,4,8,9,17,18]) (mx:=18) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(17,17,34),(18,17,35),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1362
  · exact T7_1363
  · exact T7_1364
theorem T6_392 : sieve roster 2 [(18,4,22),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,22}) (ds:=[0,1,2,4,8,9,18,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,18,40),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1366
  · exact T7_1367
theorem T6_393 : sieve roster 2 [(18,8,26),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,26}) (ds:=[0,1,2,4,8,9,18,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(26,9,35),(26,18,44),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1368
  · exact T7_1369
  · exact T7_1370
  · exact T7_1371
theorem T6_394 : sieve roster 2 [(18,9,27),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,27}) (ds:=[0,1,2,4,8,9,18,27]) (mx:=27) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(27,8,35),(27,9,36),(27,18,45),(27,27,54)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact T7_1372
  · exact T7_1373
  · exact T7_1374
  · exact T7_1375
  · exact T7_1376
theorem T6_395 : sieve roster 2 [(18,18,36),(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18,36}) (ds:=[0,1,2,4,8,9,18,36]) (mx:=36) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,9,14),(9,9,15),(9,9,16),(9,9,17),(18,8,26),(18,9,27),(18,18,14),(18,18,15),(18,18,16),(18,18,17),(18,18,19),(18,18,20),(18,18,22),(18,18,26),(18,18,27),(36,4,40),(36,8,44),(36,9,45),(36,18,54),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1377
  · exact T7_1378
  · exact T7_1379
  · exact T7_1380
  · exact T7_1381
  · exact T7_1382
  · exact T7_1383
  · exact T7_1384
  · exact T7_1385
  · exact T7_1386
  · exact T7_1387
  · exact T7_1388
  · exact T7_1389
  · exact T7_1390
  · exact T7_1391
  · exact T7_1392
  · exact T7_1393
  · exact T7_1394
  · exact T7_1395
  · exact T7_1396
theorem T5_104 : sieve roster 3 [(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,18}) (ds:=[0,1,2,4,8,9,18]) (mx:=18) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16),(9,4,13),(9,8,17),(9,9,12),(9,9,13),(9,9,14),(9,9,15),(9,9,16),(9,9,17),(18,2,20),(18,4,22),(18,8,26),(18,9,27),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_382
  · exact T6_383
  · exact T6_384
  · exact T6_385
  · exact T6_386
  · exact T6_387
  · exact T6_388
  · exact T6_389
  · exact T6_390
  · exact T6_391
  · exact T6_392
  · exact T6_393
  · exact T6_394
  · exact T6_395
theorem row5_104 : sieve roster 3 [(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := T5_104
end GP104
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_113 : sieve roster 3 [(10,4,14),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := GP113.row5_113
theorem row5_76 : sieve roster 3 [(12,2,14),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP76.row5_76
theorem row5_128 : sieve roster 3 [(12,2,14),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP128.row5_128
theorem row5_104 : sieve roster 3 [(9,9,18),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := GP104.row5_104
#print axioms row5_104
end MF25.ChapterSix.Table56
end
