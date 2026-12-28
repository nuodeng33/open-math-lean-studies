module
public import Hist56.Cuts
public import Hist56.GuidedBundle021_1
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow021.lean
section
namespace MF25.ChapterSix.Table56
namespace GP8
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(3,2,5),(2,1,3),(1,1,2)] ≤ 1 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,5} 5 5 10 ≤ 4 := (cost_cut {0,1,2,3,5} 5 5 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 5 := tab_cons (D:={0,1,2,3,5}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,3,5,10} 10 10 20 ≤ 8 := (cost_basic {0,1,2,3,5,10} 10 10 20).trans (by decide +kernel)
theorem C2 : cash [(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,3,5,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,3,5,10,20} 10 5 15 ≤ 7 := (cost_basic {0,1,2,3,5,10,20} 10 5 15).trans (by decide +kernel)
theorem C3 : cash [(10,5,15),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,5,10,20}) (by decide +kernel) C2 F2
theorem T6_13 : sieve roster 2 [(10,5,15),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,3,5,10,20} 10 10 13 ≤ 7 := (cost_basic {0,1,2,3,5,10,20} 10 10 13).trans (by decide +kernel)
theorem C4 : cash [(10,10,13),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,5,10,20}) (by decide +kernel) C2 F3
theorem T6_14 : sieve roster 2 [(10,10,13),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,3,5,10,20} 10 10 15 ≤ 7 := (cost_packed {0,1,2,3,5,10,20} 10 10 15 6 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(10,10,15),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,5,10,20}) (by decide +kernel) C2 F4
theorem T6_15 : sieve roster 2 [(10,10,15),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem C6 : cash [(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F5 : fee56 {0,1,2,3,5,10,20} 20 3 23 ≤ 6 := (cost_cut {0,1,2,3,5,10,20} 20 3 23 5 (by decide +kernel)).trans (by decide +kernel)
theorem C7 : cash [(20,3,23),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,5,10,20}) (by decide +kernel) C6 F5
theorem T6_16 : sieve roster 2 [(20,3,23),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,3,5,10,20} 20 5 25 ≤ 8 := (cost_basic {0,1,2,3,5,10,20} 20 5 25).trans (by decide +kernel)
theorem C8 : cash [(20,5,25),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,5,10,20}) (by decide +kernel) C2 F6
theorem F7 : fee56 {0,1,2,3,5,10,20,25} 25 20 45 ≤ 11 := (cost_basic {0,1,2,3,5,10,20,25} 25 20 45).trans (by decide +kernel)
theorem C9 : cash [(25,20,45),(20,5,25),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,20,25}) (by decide +kernel) C8 F7
theorem T7_28 : sieve roster 1 [(25,20,45),(20,5,25),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,3,5,10,20} 20 10 30 ≤ 9 := (cost_basic {0,1,2,3,5,10,20} 20 10 30).trans (by decide +kernel)
theorem C10 : cash [(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,5,10,20}) (by decide +kernel) C2 F8
theorem F9 : fee56 {0,1,2,3,5,10,20,30} 20 20 40 ≤ 10 := (cost_basic {0,1,2,3,5,10,20,30} 20 20 40).trans (by decide +kernel)
theorem C11 : cash [(20,20,40),(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,20,30}) (by decide +kernel) C10 F9
theorem T7_30 : sieve roster 1 [(20,20,40),(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,3,5,10,20,30} 30 10 40 ≤ 10 := (cost_basic {0,1,2,3,5,10,20,30} 30 10 40).trans (by decide +kernel)
theorem C12 : cash [(30,10,40),(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,20,30}) (by decide +kernel) C10 F10
theorem T7_31 : sieve roster 1 [(30,10,40),(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,3,5,10,20} 20 20 40 ≤ 10 := (cost_basic {0,1,2,3,5,10,20} 20 20 40).trans (by decide +kernel)
theorem C13 : cash [(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,3,5,10,20}) (by decide +kernel) C2 F11
theorem F12 : fee56 {0,1,2,3,5,10,20,40} 20 10 30 ≤ 9 := (cost_basic {0,1,2,3,5,10,20,40} 20 10 30).trans (by decide +kernel)
theorem C14 : cash [(20,10,30),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C13 F12
theorem T7_34 : sieve roster 1 [(20,10,30),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem C15 : cash [(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F13 : fee56 {0,1,2,3,5,10,20,40} 20 20 15 ≤ 5 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 15).trans (by decide +kernel)
theorem C16 : cash [(20,20,15),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F13
theorem T7_35 : sieve roster 1 [(20,20,15),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,3,5,10,20,40} 20 20 16 ≤ 5 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 16).trans (by decide +kernel)
theorem C17 : cash [(20,20,16),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F14
theorem T7_36 : sieve roster 1 [(20,20,16),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,3,5,10,20,40} 20 20 17 ≤ 5 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 17).trans (by decide +kernel)
theorem C18 : cash [(20,20,17),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F15
theorem T7_37 : sieve roster 1 [(20,20,17),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,3,5,10,20,40} 20 20 18 ≤ 5 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 18).trans (by decide +kernel)
theorem C19 : cash [(20,20,18),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F16
theorem T7_38 : sieve roster 1 [(20,20,18),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,3,5,10,20,40} 20 20 19 ≤ 5 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 19).trans (by decide +kernel)
theorem C20 : cash [(20,20,19),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F17
theorem T7_39 : sieve roster 1 [(20,20,19),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,3,5,10,20,40} 20 20 21 ≤ 6 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 21).trans (by decide +kernel)
theorem C21 : cash [(20,20,21),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F18
theorem T7_40 : sieve roster 1 [(20,20,21),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,3,5,10,20,40} 20 20 22 ≤ 7 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 22).trans (by decide +kernel)
theorem C22 : cash [(20,20,22),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F19
theorem T7_41 : sieve roster 1 [(20,20,22),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,3,5,10,20,40} 20 20 23 ≤ 8 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 23).trans (by decide +kernel)
theorem C23 : cash [(20,20,23),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C15 F20
theorem T7_42 : sieve roster 1 [(20,20,23),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,3,5,10,20,40} 20 20 25 ≤ 9 := (cost_forced {0,1,2,3,5,10,20,40} 20 20 25).trans (by decide +kernel)
theorem C24 : cash [(20,20,25),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C13 F21
theorem T7_43 : sieve roster 1 [(20,20,25),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,3,5,10,20,40} 40 5 45 ≤ 9 := (cost_basic {0,1,2,3,5,10,20,40} 40 5 45).trans (by decide +kernel)
theorem C25 : cash [(40,5,45),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,5,10,20,40}) (by decide +kernel) C13 F22
theorem T7_45 : sieve roster 1 [(40,5,45),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem T7_29 : sieve roster 1 [(25,25,50),(20,5,25),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,25,50}) (ds:=[0,1,2,3,5,10,20,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_32 : sieve roster 1 [(30,20,50),(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,30,50}) (ds:=[0,1,2,3,5,10,20,30,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_33 : sieve roster 1 [(30,30,60),(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,30,60}) (ds:=[0,1,2,3,5,10,20,30,60]) (mx:=60) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_44 : sieve roster 1 [(20,20,30),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,30,40}) (ds:=[0,1,2,3,5,10,20,30,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_46 : sieve roster 1 [(40,10,50),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,40,50}) (ds:=[0,1,2,3,5,10,20,40,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_47 : sieve roster 1 [(40,20,60),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,40,60}) (ds:=[0,1,2,3,5,10,20,40,60]) (mx:=60) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_48 : sieve roster 1 [(40,40,80),(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,40,80}) (ds:=[0,1,2,3,5,10,20,40,80]) (mx:=80) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_17 : sieve roster 2 [(20,5,25),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,25}) (ds:=[0,1,2,3,5,10,20,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,20,45),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_28
  · exact T7_29
theorem T6_18 : sieve roster 2 [(20,10,30),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,30}) (ds:=[0,1,2,3,5,10,20,30]) (mx:=30) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(30,10,40),(30,20,50),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_30
  · exact T7_31
  · exact T7_32
  · exact T7_33
theorem T6_19 : sieve roster 2 [(20,20,40),(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20,40}) (ds:=[0,1,2,3,5,10,20,40]) (mx:=40) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,10,30),(20,20,15),(20,20,16),(20,20,17),(20,20,18),(20,20,19),(20,20,21),(20,20,22),(20,20,23),(20,20,25),(20,20,30),(40,5,45),(40,10,50),(40,20,60),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_34
  · exact T7_35
  · exact T7_36
  · exact T7_37
  · exact T7_38
  · exact T7_39
  · exact T7_40
  · exact T7_41
  · exact T7_42
  · exact T7_43
  · exact T7_44
  · exact T7_45
  · exact T7_46
  · exact T7_47
  · exact T7_48
theorem T5_8 : sieve roster 3 [(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10,20}) (ds:=[0,1,2,3,5,10,20]) (mx:=20) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,5,15),(10,10,13),(10,10,15),(20,3,23),(20,5,25),(20,10,30),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_13
  · exact T6_14
  · exact T6_15
  · exact T6_16
  · exact T6_17
  · exact T6_18
  · exact T6_19
theorem row5_8 : sieve roster 3 [(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := T5_8
end GP8
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP38
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 13 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5,9,14} 9 9 18 ≤ 7 := (cost_packed {0,1,2,4,5,9,14} 9 9 18 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(9,9,18),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,9,14}) (by decide +kernel) C0 F0
theorem T6_111 : sieve roster 2 [(9,9,18),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,5,9,14,28} 14 14 17 ≤ 7 := (cost_forced {0,1,2,4,5,9,14,28} 14 14 17).trans (by decide +kernel)
theorem C3 : cash [(14,14,17),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,9,14,28}) (by decide +kernel) C2 F1
theorem T7_378 : sieve roster 1 [(14,14,17),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,5,9,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,5,9,14,28} 14 14 18).trans (by decide +kernel)
theorem C4 : cash [(14,14,18),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,9,14,28}) (by decide +kernel) C2 F2
theorem T7_379 : sieve roster 1 [(14,14,18),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,5,9,14,28} 14 14 19 ≤ 9 := (cost_forced {0,1,2,4,5,9,14,28} 14 14 19).trans (by decide +kernel)
theorem C5 : cash [(14,14,19),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,9,14,28}) (by decide +kernel) C2 F3
theorem T7_380 : sieve roster 1 [(14,14,19),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem L8_32 : sieve roster 0 [(28,28,56),(14,14,23),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_33 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_34 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_35 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_36 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_37 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_38 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_39 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_40 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_41 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_42 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_43 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_44 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_45 : sieve roster 0 [(28,28,33),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_46 : sieve roster 0 [(28,28,37),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_47 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_375 : sieve roster 1 [(19,19,38),(14,5,19),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,19,38}) (ds:=[0,1,2,4,5,9,14,19,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_376 : sieve roster 1 [(23,14,37),(14,9,23),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,23,37}) (ds:=[0,1,2,4,5,9,14,23,37]) (mx:=37) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_377 : sieve roster 1 [(23,23,46),(14,9,23),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,23,46}) (ds:=[0,1,2,4,5,9,14,23,46]) (mx:=46) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_381 : sieve roster 1 [(14,14,23),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,23,28}) (ds:=[0,1,2,4,5,9,14,23,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_32
theorem T7_382 : sieve roster 1 [(28,9,37),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,28,37}) (ds:=[0,1,2,4,5,9,14,28,37]) (mx:=37) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_383 : sieve roster 1 [(28,14,42),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,28,42}) (ds:=[0,1,2,4,5,9,14,28,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_384 : sieve roster 1 [(28,28,56),(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,28,56}) (ds:=[0,1,2,4,5,9,14,28,56]) (mx:=56) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,33),(28,28,37),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_33
  · exact L8_34
  · exact L8_35
  · exact L8_36
  · exact L8_37
  · exact L8_38
  · exact L8_39
  · exact L8_40
  · exact L8_41
  · exact L8_42
  · exact L8_43
  · exact L8_44
  · exact L8_45
  · exact L8_46
  · exact L8_47
theorem T6_112 : sieve roster 2 [(14,5,19),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,19}) (ds:=[0,1,2,4,5,9,14,19]) (mx:=19) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(19,19,38)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_375
theorem T6_113 : sieve roster 2 [(14,9,23),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,23}) (ds:=[0,1,2,4,5,9,14,23]) (mx:=23) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(23,14,37),(23,23,46)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_376
  · exact T7_377
theorem T6_114 : sieve roster 2 [(14,14,28),(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,28}) (ds:=[0,1,2,4,5,9,14,28]) (mx:=28) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,17),(14,14,18),(14,14,19),(14,14,23),(28,9,37),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_378
  · exact T7_379
  · exact T7_380
  · exact T7_381
  · exact T7_382
  · exact T7_383
  · exact T7_384
theorem T5_38 : sieve roster 3 [(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14}) (ds:=[0,1,2,4,5,9,14]) (mx:=14) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,9,18),(14,5,19),(14,9,23),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_111
  · exact T6_112
  · exact T6_113
  · exact T6_114
theorem row5_38 : sieve roster 3 [(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := T5_38
end GP38
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP103
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,9,17} 9 8 13 ≤ 6 := (cost_forced {0,1,2,4,8,9,17} 9 8 13).trans (by decide +kernel)
theorem C1 : cash [(9,8,13),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C0 F0
theorem T6_373 : sieve roster 2 [(9,8,13),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,8,9,17} 9 8 14 ≤ 6 := (cost_forced {0,1,2,4,8,9,17} 9 8 14).trans (by decide +kernel)
theorem C2 : cash [(9,8,14),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C0 F1
theorem T6_374 : sieve roster 2 [(9,8,14),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,9,17} 9 8 15 ≤ 6 := (cost_forced {0,1,2,4,8,9,17} 9 8 15).trans (by decide +kernel)
theorem C3 : cash [(9,8,15),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C0 F2
theorem T6_375 : sieve roster 2 [(9,8,15),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,8} 8 1 9 ≤ 2 := (cost_cut {0,1,2,4,8} 8 1 9 2 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 6 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C4 F3
theorem F4 : fee56 {0,1,2,4,8,9} 9 8 17 ≤ 7 := (cost_basic {0,1,2,4,8,9} 9 8 17).trans (by decide +kernel)
theorem C6 : cash [(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,9}) (by decide +kernel) C5 F4
theorem F5 : fee56 {0,1,2,4,8,9,17} 9 8 16 ≤ 7 := (cost_basic {0,1,2,4,8,9,17} 9 8 16).trans (by decide +kernel)
theorem C7 : cash [(9,8,16),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C6 F5
theorem T6_376 : sieve roster 2 [(9,8,16),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,9,17} 17 4 21 ≤ 7 := (cost_basic {0,1,2,4,8,9,17} 17 4 21).trans (by decide +kernel)
theorem C8 : cash [(17,4,21),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C6 F6
theorem T6_378 : sieve roster 2 [(17,4,21),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,9,17} 9 9 18 ≤ 8 := (cost_basic {0,1,2,4,8,9,17} 9 9 18).trans (by decide +kernel)
theorem C9 : cash [(9,9,18),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C6 F7
theorem F8 : fee56 {0,1,2,4,8,9,17,18} 18 17 35 ≤ 11 := (cost_basic {0,1,2,4,8,9,17,18} 18 17 35).trans (by decide +kernel)
theorem C10 : cash [(18,17,35),(9,9,18),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,18}) (by decide +kernel) C9 F8
theorem T7_1325 : sieve roster 1 [(18,17,35),(9,9,18),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,9,17} 17 8 25 ≤ 8 := (cost_basic {0,1,2,4,8,9,17} 17 8 25).trans (by decide +kernel)
theorem C11 : cash [(17,8,25),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C6 F9
theorem F10 : fee56 {0,1,2,4,8,9,17,25} 25 17 42 ≤ 11 := (cost_basic {0,1,2,4,8,9,17,25} 25 17 42).trans (by decide +kernel)
theorem C12 : cash [(25,17,42),(17,8,25),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,25}) (by decide +kernel) C11 F10
theorem T7_1328 : sieve roster 1 [(25,17,42),(17,8,25),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,9,17} 17 9 26 ≤ 9 := (cost_basic {0,1,2,4,8,9,17} 17 9 26).trans (by decide +kernel)
theorem C13 : cash [(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C6 F11
theorem F12 : fee56 {0,1,2,4,8,9,17,26} 17 17 34 ≤ 10 := (cost_basic {0,1,2,4,8,9,17,26} 17 17 34).trans (by decide +kernel)
theorem C14 : cash [(17,17,34),(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,26}) (by decide +kernel) C13 F12
theorem T7_1330 : sieve roster 1 [(17,17,34),(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,9,17,26} 26 9 35 ≤ 10 := (cost_basic {0,1,2,4,8,9,17,26} 26 9 35).trans (by decide +kernel)
theorem C15 : cash [(26,9,35),(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,26}) (by decide +kernel) C13 F13
theorem T7_1331 : sieve roster 1 [(26,9,35),(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,9,17} 17 17 34 ≤ 10 := (cost_basic {0,1,2,4,8,9,17} 17 17 34).trans (by decide +kernel)
theorem C16 : cash [(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,9,17}) (by decide +kernel) C6 F14
theorem F15 : fee56 {0,1,2,4,8,9,17,34} 17 9 26 ≤ 9 := (cost_basic {0,1,2,4,8,9,17,34} 17 9 26).trans (by decide +kernel)
theorem C17 : cash [(17,9,26),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C16 F15
theorem T7_1334 : sieve roster 1 [(17,9,26),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem C18 : cash [(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F16 : fee56 {0,1,2,4,8,9,17,34} 17 17 15 ≤ 5 := (cost_forced {0,1,2,4,8,9,17,34} 17 17 15).trans (by decide +kernel)
theorem C19 : cash [(17,17,15),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C18 F16
theorem T7_1335 : sieve roster 1 [(17,17,15),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,9,17,34} 17 17 16 ≤ 5 := (cost_forced {0,1,2,4,8,9,17,34} 17 17 16).trans (by decide +kernel)
theorem C20 : cash [(17,17,16),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C18 F17
theorem T7_1336 : sieve roster 1 [(17,17,16),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,9,17,34} 17 17 18 ≤ 6 := (cost_forced {0,1,2,4,8,9,17,34} 17 17 18).trans (by decide +kernel)
theorem C21 : cash [(17,17,18),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C18 F18
theorem T7_1337 : sieve roster 1 [(17,17,18),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,9,17,34} 17 17 19 ≤ 7 := (cost_forced {0,1,2,4,8,9,17,34} 17 17 19).trans (by decide +kernel)
theorem C22 : cash [(17,17,19),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C18 F19
theorem T7_1338 : sieve roster 1 [(17,17,19),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,9,17,34} 17 17 21 ≤ 8 := (cost_forced {0,1,2,4,8,9,17,34} 17 17 21).trans (by decide +kernel)
theorem C23 : cash [(17,17,21),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C18 F20
theorem T7_1339 : sieve roster 1 [(17,17,21),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,9,17,34} 17 17 25 ≤ 9 := (cost_forced {0,1,2,4,8,9,17,34} 17 17 25).trans (by decide +kernel)
theorem C24 : cash [(17,17,25),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C16 F21
theorem T7_1340 : sieve roster 1 [(17,17,25),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,9,17,34} 34 8 42 ≤ 9 := (cost_basic {0,1,2,4,8,9,17,34} 34 8 42).trans (by decide +kernel)
theorem C25 : cash [(34,8,42),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,17,34}) (by decide +kernel) C16 F22
theorem T7_1342 : sieve roster 1 [(34,8,42),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem T7_1326 : sieve roster 1 [(18,18,36),(9,9,18),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,18,36}) (ds:=[0,1,2,4,8,9,17,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1329 : sieve roster 1 [(25,25,50),(17,8,25),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,25,50}) (ds:=[0,1,2,4,8,9,17,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1332 : sieve roster 1 [(26,17,43),(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,26,43}) (ds:=[0,1,2,4,8,9,17,26,43]) (mx:=43) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1333 : sieve roster 1 [(26,26,52),(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,26,52}) (ds:=[0,1,2,4,8,9,17,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1341 : sieve roster 1 [(17,17,26),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,26,34}) (ds:=[0,1,2,4,8,9,17,26,34]) (mx:=34) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1343 : sieve roster 1 [(34,9,43),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,34,43}) (ds:=[0,1,2,4,8,9,17,34,43]) (mx:=43) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1344 : sieve roster 1 [(34,17,51),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,34,51}) (ds:=[0,1,2,4,8,9,17,34,51]) (mx:=51) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1345 : sieve roster 1 [(34,34,68),(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,34,68}) (ds:=[0,1,2,4,8,9,17,34,68]) (mx:=68) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_377 : sieve roster 2 [(9,9,18),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,18}) (ds:=[0,1,2,4,8,9,17,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,17,35),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1325
  · exact T7_1326
theorem T6_379 : sieve roster 2 [(17,8,25),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,25}) (ds:=[0,1,2,4,8,9,17,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,17,42),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1328
  · exact T7_1329
theorem T6_380 : sieve roster 2 [(17,9,26),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,26}) (ds:=[0,1,2,4,8,9,17,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(17,17,34),(26,9,35),(26,17,43),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1330
  · exact T7_1331
  · exact T7_1332
  · exact T7_1333
theorem T6_381 : sieve roster 2 [(17,17,34),(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17,34}) (ds:=[0,1,2,4,8,9,17,34]) (mx:=34) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(17,9,26),(17,17,15),(17,17,16),(17,17,18),(17,17,19),(17,17,21),(17,17,25),(17,17,26),(34,8,42),(34,9,43),(34,17,51),(34,34,68)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1334
  · exact T7_1335
  · exact T7_1336
  · exact T7_1337
  · exact T7_1338
  · exact T7_1339
  · exact T7_1340
  · exact T7_1341
  · exact T7_1342
  · exact T7_1343
  · exact T7_1344
  · exact T7_1345
theorem T5_103 : sieve roster 3 [(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,17}) (ds:=[0,1,2,4,8,9,17]) (mx:=17) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,8,13),(9,8,14),(9,8,15),(9,8,16),(9,9,18),(17,4,21),(17,8,25),(17,9,26),(17,17,34)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_373
  · exact T6_374
  · exact T6_375
  · exact T6_376
  · exact T6_377
  · exact T6_378
  · exact T6_379
  · exact T6_380
  · exact T6_381
theorem row5_103 : sieve roster 3 [(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := T5_103
end GP103
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP44
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5,10,14,28} 14 14 17 ≤ 7 := (cost_forced {0,1,2,4,5,10,14,28} 14 14 17).trans (by decide +kernel)
theorem C1 : cash [(14,14,17),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,14,28}) (by decide +kernel) C0 F0
theorem T7_419 : sieve roster 1 [(14,14,17),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,5,10,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,5,10,14,28} 14 14 18).trans (by decide +kernel)
theorem C2 : cash [(14,14,18),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,10,14,28}) (by decide +kernel) C0 F1
theorem T7_420 : sieve roster 1 [(14,14,18),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,5,10,14,28} 14 14 19 ≤ 9 := (cost_forced {0,1,2,4,5,10,14,28} 14 14 19).trans (by decide +kernel)
theorem C3 : cash [(14,14,19),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,14,28}) (by decide +kernel) C0 F2
theorem T7_421 : sieve roster 1 [(14,14,19),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,5,10,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,5,10,14,28} 14 14 20).trans (by decide +kernel)
theorem C4 : cash [(14,14,20),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,14,28}) (by decide +kernel) C0 F3
theorem T7_422 : sieve roster 1 [(14,14,20),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem L8_53 : sieve roster 0 [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_54 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_55 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_56 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_57 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_58 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_59 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_60 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_61 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_62 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_63 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_64 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_65 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_66 : sieve roster 0 [(28,28,33),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_67 : sieve roster 0 [(28,28,38),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_68 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_415 : sieve roster 1 [(20,20,40),(10,10,20),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,20,40}) (ds:=[0,1,2,4,5,10,14,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_416 : sieve roster 1 [(19,19,38),(14,5,19),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,19,38}) (ds:=[0,1,2,4,5,10,14,19,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_417 : sieve roster 1 [(24,14,38),(14,10,24),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,24,38}) (ds:=[0,1,2,4,5,10,14,24,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_418 : sieve roster 1 [(24,24,48),(14,10,24),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,24,48}) (ds:=[0,1,2,4,5,10,14,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_423 : sieve roster 1 [(14,14,24),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,24,28}) (ds:=[0,1,2,4,5,10,14,24,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_53
theorem T7_424 : sieve roster 1 [(28,10,38),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,28,38}) (ds:=[0,1,2,4,5,10,14,28,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_425 : sieve roster 1 [(28,14,42),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,28,42}) (ds:=[0,1,2,4,5,10,14,28,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_426 : sieve roster 1 [(28,28,56),(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,28,56}) (ds:=[0,1,2,4,5,10,14,28,56]) (mx:=56) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,33),(28,28,38),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_54
  · exact L8_55
  · exact L8_56
  · exact L8_57
  · exact L8_58
  · exact L8_59
  · exact L8_60
  · exact L8_61
  · exact L8_62
  · exact L8_63
  · exact L8_64
  · exact L8_65
  · exact L8_66
  · exact L8_67
  · exact L8_68
theorem T6_127 : sieve roster 2 [(10,10,20),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,20}) (ds:=[0,1,2,4,5,10,14,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_415
theorem T6_128 : sieve roster 2 [(14,5,19),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,19}) (ds:=[0,1,2,4,5,10,14,19]) (mx:=19) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(19,19,38)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_416
theorem T6_129 : sieve roster 2 [(14,10,24),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,24}) (ds:=[0,1,2,4,5,10,14,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_417
  · exact T7_418
theorem T6_130 : sieve roster 2 [(14,14,28),(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,28}) (ds:=[0,1,2,4,5,10,14,28]) (mx:=28) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,17),(14,14,18),(14,14,19),(14,14,20),(14,14,24),(28,10,38),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_419
  · exact T7_420
  · exact T7_421
  · exact T7_422
  · exact T7_423
  · exact T7_424
  · exact T7_425
  · exact T7_426
theorem T5_44 : sieve roster 3 [(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14}) (ds:=[0,1,2,4,5,10,14]) (mx:=14) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(14,5,19),(14,10,24),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_127
  · exact T6_128
  · exact T6_129
  · exact T6_130
theorem row5_44 : sieve roster 3 [(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := T5_44
end GP44
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP146
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16} 16 1 17 ≤ 3 := (cost_cut {0,1,2,4,8,16} 16 1 17 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,16,17} 16 8 24 ≤ 7 := (cost_basic {0,1,2,4,8,16,17} 16 8 24).trans (by decide +kernel)
theorem C2 : cash [(16,8,24),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,17}) (by decide +kernel) C1 F1
theorem T6_651 : sieve roster 2 [(16,8,24),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,16,17} 17 4 21 ≤ 7 := (cost_basic {0,1,2,4,8,16,17} 17 4 21).trans (by decide +kernel)
theorem C3 : cash [(17,4,21),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,16,17}) (by decide +kernel) C1 F2
theorem T6_653 : sieve roster 2 [(17,4,21),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,16,17} 16 16 32 ≤ 8 := (cost_basic {0,1,2,4,8,16,17} 16 16 32).trans (by decide +kernel)
theorem C4 : cash [(16,16,32),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,17}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,16,17,32} 32 17 49 ≤ 11 := (cost_basic {0,1,2,4,8,16,17,32} 32 17 49).trans (by decide +kernel)
theorem C5 : cash [(32,17,49),(16,16,32),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,32}) (by decide +kernel) C4 F4
theorem T7_2408 : sieve roster 1 [(32,17,49),(16,16,32),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,16,17} 17 8 25 ≤ 8 := (cost_basic {0,1,2,4,8,16,17} 17 8 25).trans (by decide +kernel)
theorem C6 : cash [(17,8,25),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,16,17}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,16,17,25} 25 17 42 ≤ 11 := (cost_basic {0,1,2,4,8,16,17,25} 25 17 42).trans (by decide +kernel)
theorem C7 : cash [(25,17,42),(17,8,25),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,25}) (by decide +kernel) C6 F6
theorem T7_2411 : sieve roster 1 [(25,17,42),(17,8,25),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,16,17} 17 16 33 ≤ 9 := (cost_basic {0,1,2,4,8,16,17} 17 16 33).trans (by decide +kernel)
theorem C8 : cash [(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,16,17}) (by decide +kernel) C1 F7
theorem F8 : fee56 {0,1,2,4,8,16,17,33} 17 17 34 ≤ 10 := (cost_basic {0,1,2,4,8,16,17,33} 17 17 34).trans (by decide +kernel)
theorem C9 : cash [(17,17,34),(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,33}) (by decide +kernel) C8 F8
theorem T7_2413 : sieve roster 1 [(17,17,34),(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,16,17,33} 33 16 49 ≤ 10 := (cost_basic {0,1,2,4,8,16,17,33} 33 16 49).trans (by decide +kernel)
theorem C10 : cash [(33,16,49),(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,33}) (by decide +kernel) C8 F9
theorem T7_2414 : sieve roster 1 [(33,16,49),(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,16,17} 17 17 34 ≤ 10 := (cost_basic {0,1,2,4,8,16,17} 17 17 34).trans (by decide +kernel)
theorem C11 : cash [(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,16,17}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,8,16,17,34} 17 16 33 ≤ 9 := (cost_basic {0,1,2,4,8,16,17,34} 17 16 33).trans (by decide +kernel)
theorem C12 : cash [(17,16,33),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F11
theorem T7_2417 : sieve roster 1 [(17,16,33),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,8,16,17,34} 17 17 14 ≤ 5 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 14).trans (by decide +kernel)
theorem C14 : cash [(17,17,14),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F12
theorem T7_2418 : sieve roster 1 [(17,17,14),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,16,17,34} 17 17 15 ≤ 5 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 15).trans (by decide +kernel)
theorem C15 : cash [(17,17,15),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F13
theorem T7_2419 : sieve roster 1 [(17,17,15),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,16,17,34} 17 17 18 ≤ 6 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 18).trans (by decide +kernel)
theorem C16 : cash [(17,17,18),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F14
theorem T7_2420 : sieve roster 1 [(17,17,18),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,16,17,34} 17 17 19 ≤ 7 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 19).trans (by decide +kernel)
theorem C17 : cash [(17,17,19),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F15
theorem T7_2421 : sieve roster 1 [(17,17,19),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,16,17,34} 17 17 20 ≤ 7 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 20).trans (by decide +kernel)
theorem C18 : cash [(17,17,20),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F16
theorem T7_2422 : sieve roster 1 [(17,17,20),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,16,17,34} 17 17 21 ≤ 8 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 21).trans (by decide +kernel)
theorem C19 : cash [(17,17,21),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F17
theorem T7_2423 : sieve roster 1 [(17,17,21),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,16,17,34} 17 17 22 ≤ 8 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 22).trans (by decide +kernel)
theorem C20 : cash [(17,17,22),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F18
theorem T7_2424 : sieve roster 1 [(17,17,22),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,16,17,34} 17 17 23 ≤ 8 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 23).trans (by decide +kernel)
theorem C21 : cash [(17,17,23),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F19
theorem T7_2425 : sieve roster 1 [(17,17,23),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,16,17,34} 17 17 24 ≤ 8 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 24).trans (by decide +kernel)
theorem C22 : cash [(17,17,24),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C13 F20
theorem T7_2426 : sieve roster 1 [(17,17,24),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,16,17,34} 17 17 25 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 25).trans (by decide +kernel)
theorem C23 : cash [(17,17,25),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F21
theorem T7_2427 : sieve roster 1 [(17,17,25),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,16,17,34} 17 17 26 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 26).trans (by decide +kernel)
theorem C24 : cash [(17,17,26),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F22
theorem T7_2428 : sieve roster 1 [(17,17,26),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,16,17,34} 17 17 27 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 27).trans (by decide +kernel)
theorem C25 : cash [(17,17,27),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F23
theorem T7_2429 : sieve roster 1 [(17,17,27),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,16,17,34} 17 17 28 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 28).trans (by decide +kernel)
theorem C26 : cash [(17,17,28),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F24
theorem T7_2430 : sieve roster 1 [(17,17,28),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,16,17,34} 17 17 29 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 29).trans (by decide +kernel)
theorem C27 : cash [(17,17,29),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F25
theorem T7_2431 : sieve roster 1 [(17,17,29),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,16,17,34} 17 17 30 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 30).trans (by decide +kernel)
theorem C28 : cash [(17,17,30),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F26
theorem T7_2432 : sieve roster 1 [(17,17,30),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,16,17,34} 17 17 31 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 31).trans (by decide +kernel)
theorem C29 : cash [(17,17,31),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F27
theorem T7_2433 : sieve roster 1 [(17,17,31),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,16,17,34} 17 17 32 ≤ 9 := (cost_forced {0,1,2,4,8,16,17,34} 17 17 32).trans (by decide +kernel)
theorem C30 : cash [(17,17,32),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F28
theorem T7_2434 : sieve roster 1 [(17,17,32),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,16,17,34} 34 8 42 ≤ 9 := (cost_basic {0,1,2,4,8,16,17,34} 34 8 42).trans (by decide +kernel)
theorem C31 : cash [(34,8,42),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,16,17,34}) (by decide +kernel) C11 F29
theorem T7_2436 : sieve roster 1 [(34,8,42),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem T7_2409 : sieve roster 1 [(32,32,64),(16,16,32),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32,64}) (ds:=[0,1,2,4,8,16,17,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2412 : sieve roster 1 [(25,25,50),(17,8,25),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,25,50}) (ds:=[0,1,2,4,8,16,17,25,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2415 : sieve roster 1 [(33,17,50),(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,33,50}) (ds:=[0,1,2,4,8,16,17,33,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2416 : sieve roster 1 [(33,33,66),(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,33,66}) (ds:=[0,1,2,4,8,16,17,33,66]) (mx:=66) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2435 : sieve roster 1 [(17,17,33),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,33,34}) (ds:=[0,1,2,4,8,16,17,33,34]) (mx:=34) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2437 : sieve roster 1 [(34,16,50),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,34,50}) (ds:=[0,1,2,4,8,16,17,34,50]) (mx:=50) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2438 : sieve roster 1 [(34,17,51),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,34,51}) (ds:=[0,1,2,4,8,16,17,34,51]) (mx:=51) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2439 : sieve roster 1 [(34,34,68),(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,34,68}) (ds:=[0,1,2,4,8,16,17,34,68]) (mx:=68) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_652 : sieve roster 2 [(16,16,32),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,32}) (ds:=[0,1,2,4,8,16,17,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,17,49),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2408
  · exact T7_2409
theorem T6_654 : sieve roster 2 [(17,8,25),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,25}) (ds:=[0,1,2,4,8,16,17,25]) (mx:=25) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(25,17,42),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2411
  · exact T7_2412
theorem T6_655 : sieve roster 2 [(17,16,33),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,33}) (ds:=[0,1,2,4,8,16,17,33]) (mx:=33) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(17,17,34),(33,16,49),(33,17,50),(33,33,66)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2413
  · exact T7_2414
  · exact T7_2415
  · exact T7_2416
theorem T6_656 : sieve roster 2 [(17,17,34),(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17,34}) (ds:=[0,1,2,4,8,16,17,34]) (mx:=34) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(17,16,33),(17,17,14),(17,17,15),(17,17,18),(17,17,19),(17,17,20),(17,17,21),(17,17,22),(17,17,23),(17,17,24),(17,17,25),(17,17,26),(17,17,27),(17,17,28),(17,17,29),(17,17,30),(17,17,31),(17,17,32),(17,17,33),(34,8,42),(34,16,50),(34,17,51),(34,34,68)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2417
  · exact T7_2418
  · exact T7_2419
  · exact T7_2420
  · exact T7_2421
  · exact T7_2422
  · exact T7_2423
  · exact T7_2424
  · exact T7_2425
  · exact T7_2426
  · exact T7_2427
  · exact T7_2428
  · exact T7_2429
  · exact T7_2430
  · exact T7_2431
  · exact T7_2432
  · exact T7_2433
  · exact T7_2434
  · exact T7_2435
  · exact T7_2436
  · exact T7_2437
  · exact T7_2438
  · exact T7_2439
theorem T5_146 : sieve roster 3 [(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16,17}) (ds:=[0,1,2,4,8,16,17]) (mx:=17) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,32),(17,4,21),(17,8,25),(17,16,33),(17,17,34)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_651
  · exact T6_652
  · exact T6_653
  · exact T6_654
  · exact T6_655
  · exact T6_656
theorem row5_146 : sieve roster 3 [(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_146
end GP146
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP24
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 8 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,6,12} 12 2 14 ≤ 4 := (cost_cut {0,1,2,3,6,12} 12 2 14 3 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,3,6,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,3,6,12,14} 12 12 24 ≤ 8 := (cost_basic {0,1,2,3,6,12,14} 12 12 24).trans (by decide +kernel)
theorem C2 : cash [(12,12,24),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,14}) (by decide +kernel) C1 F1
theorem T6_53 : sieve roster 2 [(12,12,24),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,3,6,12,14} 14 6 20 ≤ 8 := (cost_basic {0,1,2,3,6,12,14} 14 6 20).trans (by decide +kernel)
theorem C3 : cash [(14,6,20),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,14}) (by decide +kernel) C1 F2
theorem T6_54 : sieve roster 2 [(14,6,20),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(3,3,6),(2,1,3),(1,1,2)] ≤ 2 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,3,6} 6 6 12 ≤ 5 := (cost_cut {0,1,2,3,6} 6 6 12 9 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,3,6}) (by decide +kernel) C4 F3
theorem C6 : cash [(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,3,6,12}) (by decide +kernel) C5 F0
theorem F4 : fee56 {0,1,2,3,6,12,14} 14 12 26 ≤ 9 := (cost_basic {0,1,2,3,6,12,14} 14 12 26).trans (by decide +kernel)
theorem C7 : cash [(14,12,26),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,14}) (by decide +kernel) C6 F4
theorem T6_55 : sieve roster 2 [(14,12,26),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem C8 : cash [(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F5 : fee56 {0,1,2,3,6,12,14,28} 14 14 17 ≤ 8 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 17).trans (by decide +kernel)
theorem C9 : cash [(14,14,17),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F5
theorem T7_125 : sieve roster 1 [(14,14,17),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,3,6,12,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 18).trans (by decide +kernel)
theorem C10 : cash [(14,14,18),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F6
theorem T7_126 : sieve roster 1 [(14,14,18),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,3,6,12,14,28} 14 14 19 ≤ 8 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 19).trans (by decide +kernel)
theorem C11 : cash [(14,14,19),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F7
theorem T7_127 : sieve roster 1 [(14,14,19),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,3,6,12,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 20).trans (by decide +kernel)
theorem C12 : cash [(14,14,20),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F8
theorem T7_128 : sieve roster 1 [(14,14,20),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,3,6,12,14,28} 14 14 21 ≤ 9 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 21).trans (by decide +kernel)
theorem C13 : cash [(14,14,21),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F9
theorem T7_129 : sieve roster 1 [(14,14,21),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,3,6,12,14,28} 14 14 22 ≤ 9 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 22).trans (by decide +kernel)
theorem C14 : cash [(14,14,22),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F10
theorem T7_130 : sieve roster 1 [(14,14,22),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,3,6,12,14,28} 14 14 23 ≤ 9 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 23).trans (by decide +kernel)
theorem C15 : cash [(14,14,23),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F11
theorem T7_131 : sieve roster 1 [(14,14,23),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,3,6,12,14,28} 14 14 24 ≤ 9 := (cost_forced {0,1,2,3,6,12,14,28} 14 14 24).trans (by decide +kernel)
theorem C16 : cash [(14,14,24),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C8 F12
theorem T7_132 : sieve roster 1 [(14,14,24),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,3,6,12,14} 14 14 28 ≤ 10 := (cost_basic {0,1,2,3,6,12,14} 14 14 28).trans (by decide +kernel)
theorem C17 : cash [(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,14}) (by decide +kernel) C1 F13
theorem F14 : fee56 {0,1,2,3,6,12,14,28} 14 14 26 ≤ 10 := (cost_basic {0,1,2,3,6,12,14,28} 14 14 26).trans (by decide +kernel)
theorem C18 : cash [(14,14,26),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C17 F14
theorem T7_133 : sieve roster 1 [(14,14,26),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,3,6,12,14,28} 28 12 40 ≤ 10 := (cost_basic {0,1,2,3,6,12,14,28} 28 12 40).trans (by decide +kernel)
theorem C19 : cash [(28,12,40),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C17 F15
theorem T7_134 : sieve roster 1 [(28,12,40),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem C20 : cash [(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,6,12,14}) (by decide +kernel) C6 F13
theorem F16 : fee56 {0,1,2,3,6,12,14,28} 28 14 42 ≤ 11 := (cost_basic {0,1,2,3,6,12,14,28} 28 14 42).trans (by decide +kernel)
theorem C21 : cash [(28,14,42),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,28}) (by decide +kernel) C20 F16
theorem T7_135 : sieve roster 1 [(28,14,42),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem L8_10 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_11 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_12 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_13 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_14 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_15 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_16 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_17 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_18 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_19 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_20 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_21 : sieve roster 0 [(28,28,31),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_22 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_23 : sieve roster 0 [(28,28,40),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_24 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_136 : sieve roster 1 [(28,28,56),(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,14,28,56}) (ds:=[0,1,2,3,6,12,14,28,56]) (mx:=56) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,34),(28,28,40),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_10
  · exact L8_11
  · exact L8_12
  · exact L8_13
  · exact L8_14
  · exact L8_15
  · exact L8_16
  · exact L8_17
  · exact L8_18
  · exact L8_19
  · exact L8_20
  · exact L8_21
  · exact L8_22
  · exact L8_23
  · exact L8_24
theorem T6_56 : sieve roster 2 [(14,14,28),(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,14,28}) (ds:=[0,1,2,3,6,12,14,28]) (mx:=28) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,17),(14,14,18),(14,14,19),(14,14,20),(14,14,21),(14,14,22),(14,14,23),(14,14,24),(14,14,26),(28,12,40),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_125
  · exact T7_126
  · exact T7_127
  · exact T7_128
  · exact T7_129
  · exact T7_130
  · exact T7_131
  · exact T7_132
  · exact T7_133
  · exact T7_134
  · exact T7_135
  · exact T7_136
theorem T5_24 : sieve roster 3 [(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,14}) (ds:=[0,1,2,3,6,12,14]) (mx:=14) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(14,6,20),(14,12,26),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_53
  · exact T6_54
  · exact T6_55
  · exact T6_56
theorem row5_24 : sieve roster 3 [(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := T5_24
end GP24
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP65
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,10} 10 4 14 ≤ 6 := (cost_basic {0,1,2,4,6,10} 10 4 14).trans (by decide +kernel)
theorem C2 : cash [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,6,10,14} 10 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,14} 10 6 16).trans (by decide +kernel)
theorem C3 : cash [(10,6,16),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,14}) (by decide +kernel) C2 F2
theorem T6_199 : sieve roster 2 [(10,6,16),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,6,10,14} 14 4 18 ≤ 7 := (cost_basic {0,1,2,4,6,10,14} 14 4 18).trans (by decide +kernel)
theorem C4 : cash [(14,4,18),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,14}) (by decide +kernel) C2 F3
theorem T6_201 : sieve roster 2 [(14,4,18),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,10,14} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,14} 10 10 20).trans (by decide +kernel)
theorem C5 : cash [(10,10,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,14}) (by decide +kernel) C2 F4
theorem F5 : fee56 {0,1,2,4,6,10,14,20} 20 14 34 ≤ 11 := (cost_basic {0,1,2,4,6,10,14,20} 20 14 34).trans (by decide +kernel)
theorem C6 : cash [(20,14,34),(10,10,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,20}) (by decide +kernel) C5 F5
theorem T7_628 : sieve roster 1 [(20,14,34),(10,10,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,10,14} 14 6 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,14} 14 6 20).trans (by decide +kernel)
theorem C7 : cash [(14,6,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,14}) (by decide +kernel) C2 F6
theorem C8 : cash [(20,14,34),(14,6,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,20}) (by decide +kernel) C7 F5
theorem T7_631 : sieve roster 1 [(20,14,34),(14,6,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,10,14} 14 10 24 ≤ 9 := (cost_basic {0,1,2,4,6,10,14} 14 10 24).trans (by decide +kernel)
theorem C9 : cash [(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,14}) (by decide +kernel) C2 F7
theorem F8 : fee56 {0,1,2,4,6,10,14,24} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,10,14,24} 14 14 28).trans (by decide +kernel)
theorem C10 : cash [(14,14,28),(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,24}) (by decide +kernel) C9 F8
theorem T7_633 : sieve roster 1 [(14,14,28),(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,6,10,14,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,6,10,14,24} 24 10 34).trans (by decide +kernel)
theorem C11 : cash [(24,10,34),(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,24}) (by decide +kernel) C9 F9
theorem T7_634 : sieve roster 1 [(24,10,34),(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,6,10,14} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,10,14} 14 14 28).trans (by decide +kernel)
theorem C12 : cash [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,10,14}) (by decide +kernel) C2 F10
theorem F11 : fee56 {0,1,2,4,6,10,14,28} 14 10 24 ≤ 9 := (cost_basic {0,1,2,4,6,10,14,28} 14 10 24).trans (by decide +kernel)
theorem C13 : cash [(14,10,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C12 F11
theorem T7_637 : sieve roster 1 [(14,10,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem C14 : cash [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,6,10,14,28} 14 14 16 ≤ 7 := (cost_forced {0,1,2,4,6,10,14,28} 14 14 16).trans (by decide +kernel)
theorem C15 : cash [(14,14,16),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C14 F12
theorem T7_638 : sieve roster 1 [(14,14,16),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,6,10,14,28} 14 14 17 ≤ 7 := (cost_forced {0,1,2,4,6,10,14,28} 14 14 17).trans (by decide +kernel)
theorem C16 : cash [(14,14,17),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C14 F13
theorem T7_639 : sieve roster 1 [(14,14,17),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,6,10,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,10,14,28} 14 14 18).trans (by decide +kernel)
theorem C17 : cash [(14,14,18),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C14 F14
theorem T7_640 : sieve roster 1 [(14,14,18),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,6,10,14,28} 14 14 19 ≤ 8 := (cost_forced {0,1,2,4,6,10,14,28} 14 14 19).trans (by decide +kernel)
theorem C18 : cash [(14,14,19),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C14 F15
theorem T7_641 : sieve roster 1 [(14,14,19),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,6,10,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,10,14,28} 14 14 20).trans (by decide +kernel)
theorem C19 : cash [(14,14,20),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C12 F16
theorem T7_642 : sieve roster 1 [(14,14,20),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,10,14,28} 28 6 34 ≤ 9 := (cost_basic {0,1,2,4,6,10,14,28} 28 6 34).trans (by decide +kernel)
theorem C20 : cash [(28,6,34),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C12 F17
theorem T7_644 : sieve roster 1 [(28,6,34),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem L8_137 : sieve roster 0 [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_138 : sieve roster 0 [(28,28,56),(28,14,42),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F18 : fee56 {0,1,2,4,6,10,14,28} 28 14 42 ≤ 11 := (cost_basic {0,1,2,4,6,10,14,28} 28 14 42).trans (by decide +kernel)
theorem C21 : cash [(28,14,42),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,10,14,28}) (by decide +kernel) C12 F18
theorem F19 : fee56 {0,1,2,4,6,10,14,28,42} 42 14 56 ≤ 12 := (cost_basic {0,1,2,4,6,10,14,28,42} 42 14 56).trans (by decide +kernel)
theorem C22 : cash [(42,14,56),(28,14,42),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,14,28,42}) (by decide +kernel) C21 F19
theorem L8_139 : sieve roster 0 [(42,14,56),(28,14,42),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C22 (by decide +kernel)
theorem L8_140 : sieve roster 0 [(28,14,42),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_141 : sieve roster 0 [(28,28,18),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_142 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_143 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_144 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_145 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_146 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_147 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_148 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_149 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_150 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_151 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_152 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_153 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_154 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_155 : sieve roster 0 [(28,28,38),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_156 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_629 : sieve roster 1 [(20,20,40),(10,10,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20,40}) (ds:=[0,1,2,4,6,10,14,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_632 : sieve roster 1 [(20,20,40),(14,6,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20,40}) (ds:=[0,1,2,4,6,10,14,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_635 : sieve roster 1 [(24,14,38),(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,24,38}) (ds:=[0,1,2,4,6,10,14,24,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_636 : sieve roster 1 [(24,24,48),(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,24,48}) (ds:=[0,1,2,4,6,10,14,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_643 : sieve roster 1 [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,24,28}) (ds:=[0,1,2,4,6,10,14,24,28]) (mx:=28) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_137
theorem T7_645 : sieve roster 1 [(28,10,38),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,28,38}) (ds:=[0,1,2,4,6,10,14,28,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_646 : sieve roster 1 [(28,14,42),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,28,42}) (ds:=[0,1,2,4,6,10,14,28,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(42,14,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_138
  · exact L8_139
theorem T7_647 : sieve roster 1 [(28,28,56),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,28,56}) (ds:=[0,1,2,4,6,10,14,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,14,42),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,38),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_140
  · exact L8_141
  · exact L8_142
  · exact L8_143
  · exact L8_144
  · exact L8_145
  · exact L8_146
  · exact L8_147
  · exact L8_148
  · exact L8_149
  · exact L8_150
  · exact L8_151
  · exact L8_152
  · exact L8_153
  · exact L8_154
  · exact L8_155
  · exact L8_156
theorem T6_200 : sieve roster 2 [(10,10,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20}) (ds:=[0,1,2,4,6,10,14,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_628
  · exact T7_629
theorem T6_202 : sieve roster 2 [(14,6,20),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20}) (ds:=[0,1,2,4,6,10,14,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_631
  · exact T7_632
theorem T6_203 : sieve roster 2 [(14,10,24),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,24}) (ds:=[0,1,2,4,6,10,14,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(24,10,34),(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_633
  · exact T7_634
  · exact T7_635
  · exact T7_636
theorem T6_204 : sieve roster 2 [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,28}) (ds:=[0,1,2,4,6,10,14,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,10,24),(14,14,16),(14,14,17),(14,14,18),(14,14,19),(14,14,20),(14,14,24),(28,6,34),(28,10,38),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_637
  · exact T7_638
  · exact T7_639
  · exact T7_640
  · exact T7_641
  · exact T7_642
  · exact T7_643
  · exact T7_644
  · exact T7_645
  · exact T7_646
  · exact T7_647
theorem T5_65 : sieve roster 3 [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14}) (ds:=[0,1,2,4,6,10,14]) (mx:=14) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,6,16),(10,10,20),(14,4,18),(14,6,20),(14,10,24),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_199
  · exact T6_200
  · exact T6_201
  · exact T6_202
  · exact T6_203
  · exact T6_204
theorem row5_65 : sieve roster 3 [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := T5_65
end GP65
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP144
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16} 8 8 10 ≤ 4 := (cost_packed {0,1,2,4,8,16} 8 8 10 0 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10,16} 8 8 12 ≤ 6 := (cost_basic {0,1,2,4,8,10,16} 8 8 12).trans (by decide +kernel)
theorem C2 : cash [(8,8,12),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F1
theorem T6_618 : sieve roster 2 [(8,8,12),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,10,16} 8 8 13 ≤ 6 := (cost_basic {0,1,2,4,8,10,16} 8 8 13).trans (by decide +kernel)
theorem C3 : cash [(8,8,13),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F2
theorem T6_619 : sieve roster 2 [(8,8,13),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10,16} 8 8 14 ≤ 6 := (cost_basic {0,1,2,4,8,10,16} 8 8 14).trans (by decide +kernel)
theorem C4 : cash [(8,8,14),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F3
theorem T6_620 : sieve roster 2 [(8,8,14),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,10,16} 8 8 15 ≤ 6 := (cost_basic {0,1,2,4,8,10,16} 8 8 15).trans (by decide +kernel)
theorem C5 : cash [(8,8,15),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F4
theorem T6_621 : sieve roster 2 [(8,8,15),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,10,16} 10 4 14 ≤ 6 := (cost_basic {0,1,2,4,8,10,16} 10 4 14).trans (by decide +kernel)
theorem C6 : cash [(10,4,14),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F5
theorem T6_622 : sieve roster 2 [(10,4,14),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem C7 : cash [(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F6 : fee56 {0,1,2,4,8,10,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,8,10,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C8 : cash [(16,2,18),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C7 F6
theorem T6_625 : sieve roster 2 [(16,2,18),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,10,16} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,16} 10 8 18).trans (by decide +kernel)
theorem C9 : cash [(10,8,18),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F7
theorem F8 : fee56 {0,1,2,4,8,10,16,18} 18 16 34 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,18} 18 16 34).trans (by decide +kernel)
theorem C10 : cash [(18,16,34),(10,8,18),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,18}) (by decide +kernel) C9 F8
theorem T7_2285 : sieve roster 1 [(18,16,34),(10,8,18),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,10,16} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,16} 10 10 20).trans (by decide +kernel)
theorem C11 : cash [(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F9
theorem F10 : fee56 {0,1,2,4,8,10,16,20} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,20} 16 16 32).trans (by decide +kernel)
theorem C12 : cash [(16,16,32),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C11 F10
theorem T7_2287 : sieve roster 1 [(16,16,32),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,10,16,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,20} 20 10 30).trans (by decide +kernel)
theorem C13 : cash [(20,10,30),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C11 F11
theorem T7_2288 : sieve roster 1 [(20,10,30),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,10,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,10,16} 16 4 20).trans (by decide +kernel)
theorem C14 : cash [(16,4,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F12
theorem F13 : fee56 {0,1,2,4,8,10,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,20} 20 16 36).trans (by decide +kernel)
theorem C15 : cash [(20,16,36),(16,4,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C14 F13
theorem T7_2292 : sieve roster 1 [(20,16,36),(16,4,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,10,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,10,16} 16 8 24).trans (by decide +kernel)
theorem C16 : cash [(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F14
theorem F15 : fee56 {0,1,2,4,8,10,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,24} 16 16 32).trans (by decide +kernel)
theorem C17 : cash [(16,16,32),(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,24}) (by decide +kernel) C16 F15
theorem T7_2294 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,10,16,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,24} 24 10 34).trans (by decide +kernel)
theorem C18 : cash [(24,10,34),(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,24}) (by decide +kernel) C16 F16
theorem T7_2295 : sieve roster 1 [(24,10,34),(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,10,16} 16 10 26 ≤ 9 := (cost_basic {0,1,2,4,8,10,16} 16 10 26).trans (by decide +kernel)
theorem C19 : cash [(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F17
theorem F18 : fee56 {0,1,2,4,8,10,16,26} 26 8 34 ≤ 9 := (cost_basic {0,1,2,4,8,10,16,26} 26 8 34).trans (by decide +kernel)
theorem C20 : cash [(26,8,34),(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,26}) (by decide +kernel) C19 F18
theorem T7_2299 : sieve roster 1 [(26,8,34),(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,10,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16} 16 16 32).trans (by decide +kernel)
theorem C21 : cash [(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F19
theorem F20 : fee56 {0,1,2,4,8,10,16,32} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,16,32} 10 10 20).trans (by decide +kernel)
theorem C22 : cash [(10,10,20),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C21 F20
theorem T7_2303 : sieve roster 1 [(10,10,20),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,10,16,32} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,10,16,32} 16 8 24).trans (by decide +kernel)
theorem C23 : cash [(16,8,24),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C21 F21
theorem T7_2304 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem C24 : cash [(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F22 : fee56 {0,1,2,4,8,10,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 14).trans (by decide +kernel)
theorem C25 : cash [(16,16,14),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C24 F22
theorem T7_2306 : sieve roster 1 [(16,16,14),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,10,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 15).trans (by decide +kernel)
theorem C26 : cash [(16,16,15),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C24 F23
theorem T7_2307 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,10,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 17).trans (by decide +kernel)
theorem C27 : cash [(16,16,17),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C24 F24
theorem T7_2308 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,10,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 18).trans (by decide +kernel)
theorem C28 : cash [(16,16,18),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C24 F25
theorem T7_2309 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,10,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 19).trans (by decide +kernel)
theorem C29 : cash [(16,16,19),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C24 F26
theorem T7_2310 : sieve roster 1 [(16,16,19),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,10,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 20).trans (by decide +kernel)
theorem C30 : cash [(16,16,20),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C21 F27
theorem T7_2311 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,10,16,32} 32 4 36 ≤ 8 := (cost_basic {0,1,2,4,8,10,16,32} 32 4 36).trans (by decide +kernel)
theorem C31 : cash [(32,4,36),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C21 F28
theorem T7_2314 : sieve roster 1 [(32,4,36),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem C32 : cash [(20,16,36),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C11 F13
theorem F29 : fee56 {0,1,2,4,8,10,16,20,36} 36 20 56 ≤ 13 := (cost_basic {0,1,2,4,8,10,16,20,36} 36 20 56).trans (by decide +kernel)
theorem C33 : cash [(36,20,56),(20,16,36),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,16,20,36}) (by decide +kernel) C32 F29
theorem L8_709 : sieve roster 0 [(36,20,56),(20,16,36),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C33 (by decide +kernel)
theorem F30 : fee56 {0,1,2,4,8,10,16,20} 20 20 40 ≤ 12 := (cost_basic {0,1,2,4,8,10,16,20} 20 20 40).trans (by decide +kernel)
theorem C34 : cash [(20,20,40),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C11 F30
theorem F31 : fee56 {0,1,2,4,8,10,16,20,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,10,16,20,40} 40 16 56).trans (by decide +kernel)
theorem C35 : cash [(40,16,56),(20,20,40),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,16,20,40}) (by decide +kernel) C34 F31
theorem L8_710 : sieve roster 0 [(40,16,56),(20,20,40),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C35 (by decide +kernel)
theorem F32 : fee56 {0,1,2,4,8,10,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 24).trans (by decide +kernel)
theorem C36 : cash [(16,16,24),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C21 F32
theorem F33 : fee56 {0,1,2,4,8,10,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,10,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C37 : cash [(32,24,56),(16,16,24),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,16,24,32}) (by decide +kernel) C36 F33
theorem L8_711 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C37 (by decide +kernel)
theorem T7_2286 : sieve roster 1 [(18,18,36),(10,8,18),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,18,36}) (ds:=[0,1,2,4,8,10,16,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2289 : sieve roster 1 [(20,16,36),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,36}) (ds:=[0,1,2,4,8,10,16,20,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_709
theorem T7_2290 : sieve roster 1 [(20,20,40),(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,40}) (ds:=[0,1,2,4,8,10,16,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_710
theorem T7_2293 : sieve roster 1 [(20,20,40),(16,4,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,40}) (ds:=[0,1,2,4,8,10,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2296 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24,40}) (ds:=[0,1,2,4,8,10,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2297 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24,48}) (ds:=[0,1,2,4,8,10,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2298 : sieve roster 1 [(16,16,32),(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,32}) (ds:=[0,1,2,4,8,10,16,26,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2300 : sieve roster 1 [(26,10,36),(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,36}) (ds:=[0,1,2,4,8,10,16,26,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2301 : sieve roster 1 [(26,16,42),(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,42}) (ds:=[0,1,2,4,8,10,16,26,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2302 : sieve roster 1 [(26,26,52),(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,52}) (ds:=[0,1,2,4,8,10,16,26,52]) (mx:=52) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2305 : sieve roster 1 [(16,10,26),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,32}) (ds:=[0,1,2,4,8,10,16,26,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2312 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24,32}) (ds:=[0,1,2,4,8,10,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_711
theorem T7_2313 : sieve roster 1 [(16,16,26),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,32}) (ds:=[0,1,2,4,8,10,16,26,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2315 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,40}) (ds:=[0,1,2,4,8,10,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2316 : sieve roster 1 [(32,10,42),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,42}) (ds:=[0,1,2,4,8,10,16,32,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2317 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,48}) (ds:=[0,1,2,4,8,10,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2318 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,64}) (ds:=[0,1,2,4,8,10,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_623 : sieve roster 2 [(10,8,18),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,18}) (ds:=[0,1,2,4,8,10,16,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2285
  · exact T7_2286
theorem T6_624 : sieve roster 2 [(10,10,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20}) (ds:=[0,1,2,4,8,10,16,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,10,30),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2287
  · exact T7_2288
  · exact T7_2289
  · exact T7_2290
theorem T6_626 : sieve roster 2 [(16,4,20),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20}) (ds:=[0,1,2,4,8,10,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2292
  · exact T7_2293
theorem T6_627 : sieve roster 2 [(16,8,24),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24}) (ds:=[0,1,2,4,8,10,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,10,34),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2294
  · exact T7_2295
  · exact T7_2296
  · exact T7_2297
theorem T6_628 : sieve roster 2 [(16,10,26),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26}) (ds:=[0,1,2,4,8,10,16,26]) (mx:=26) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(26,8,34),(26,10,36),(26,16,42),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact T7_2298
  · exact T7_2299
  · exact T7_2300
  · exact T7_2301
  · exact T7_2302
theorem T6_629 : sieve roster 2 [(16,16,32),(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32}) (ds:=[0,1,2,4,8,10,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(16,8,24),(16,10,26),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,24),(16,16,26),(32,4,36),(32,8,40),(32,10,42),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2303
  · exact T7_2304
  · exact T7_2305
  · exact T7_2306
  · exact T7_2307
  · exact T7_2308
  · exact T7_2309
  · exact T7_2310
  · exact T7_2311
  · exact T7_2312
  · exact T7_2313
  · exact T7_2314
  · exact T7_2315
  · exact T7_2316
  · exact T7_2317
  · exact T7_2318
theorem T5_144 : sieve roster 3 [(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16}) (ds:=[0,1,2,4,8,10,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,12),(8,8,13),(8,8,14),(8,8,15),(10,4,14),(10,8,18),(10,10,20),(16,2,18),(16,4,20),(16,8,24),(16,10,26),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_618
  · exact T6_619
  · exact T6_620
  · exact T6_621
  · exact T6_622
  · exact T6_623
  · exact T6_624
  · exact T6_625
  · exact T6_626
  · exact T6_627
  · exact T6_628
  · exact T6_629
theorem row5_144 : sieve roster 3 [(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_144
end GP144
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP66
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 15 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,10,16} 6 6 12 ≤ 5 := (cost_cut {0,1,2,4,6,10,16} 6 6 12 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,6,12),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C0 F0
theorem T6_205 : sieve roster 2 [(6,6,12),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,6} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C2 F1
theorem F2 : fee56 {0,1,2,4,6,10} 10 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,10} 10 6 16).trans (by decide +kernel)
theorem C4 : cash [(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 14 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C3 F2
theorem F3 : fee56 {0,1,2,4,6,10,16} 10 4 14 ≤ 6 := (cost_basic {0,1,2,4,6,10,16} 10 4 14).trans (by decide +kernel)
theorem C5 : cash [(10,4,14),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F3
theorem T6_206 : sieve roster 2 [(10,4,14),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,10,16} 10 6 12 ≤ 6 := (cost_basic {0,1,2,4,6,10,16} 10 6 12).trans (by decide +kernel)
theorem C6 : cash [(10,6,12),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F4
theorem T6_207 : sieve roster 2 [(10,6,12),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,10,16} 10 6 13 ≤ 6 := (cost_forced {0,1,2,4,6,10,16} 10 6 13).trans (by decide +kernel)
theorem C7 : cash [(10,6,13),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F5
theorem T6_208 : sieve roster 2 [(10,6,13),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem B0 : gpK [(10,6,15),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 10 6 15 [(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_210 : sieve roster 2 [(10,6,15),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem F6 : fee56 {0,1,2,4,6,10,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,6,10,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C8 : cash [(16,2,18),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C0 F6
theorem T6_212 : sieve roster 2 [(16,2,18),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,10,16} 10 6 14 ≤ 7 := (cost_basic {0,1,2,4,6,10,16} 10 6 14).trans (by decide +kernel)
theorem C9 : cash [(10,6,14),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F7
theorem F8 : fee56 {0,1,2,4,6,10,14,16} 16 14 30 ≤ 11 := (cost_basic {0,1,2,4,6,10,14,16} 16 14 30).trans (by decide +kernel)
theorem C10 : cash [(16,14,30),(10,6,14),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,16}) (by decide +kernel) C9 F8
theorem T7_653 : sieve roster 1 [(16,14,30),(10,6,14),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,6,10,16} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,16} 10 10 20).trans (by decide +kernel)
theorem C11 : cash [(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F9
theorem F10 : fee56 {0,1,2,4,6,10,16,20} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,10,16,20} 16 16 32).trans (by decide +kernel)
theorem C12 : cash [(16,16,32),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F10
theorem T7_657 : sieve roster 1 [(16,16,32),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,6,10,16,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,6,10,16,20} 20 10 30).trans (by decide +kernel)
theorem C13 : cash [(20,10,30),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F11
theorem T7_658 : sieve roster 1 [(20,10,30),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,6,10,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,6,10,16} 16 4 20).trans (by decide +kernel)
theorem C14 : cash [(16,4,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F12
theorem F13 : fee56 {0,1,2,4,6,10,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,6,10,16,20} 20 16 36).trans (by decide +kernel)
theorem C15 : cash [(20,16,36),(16,4,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C14 F13
theorem T7_662 : sieve roster 1 [(20,16,36),(16,4,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,6,10,16} 16 6 22 ≤ 8 := (cost_basic {0,1,2,4,6,10,16} 16 6 22).trans (by decide +kernel)
theorem C16 : cash [(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F14
theorem F15 : fee56 {0,1,2,4,6,10,16,22} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,10,16,22} 16 16 32).trans (by decide +kernel)
theorem C17 : cash [(16,16,32),(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,22}) (by decide +kernel) C16 F15
theorem T7_664 : sieve roster 1 [(16,16,32),(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,6,10,16,22} 22 10 32 ≤ 10 := (cost_basic {0,1,2,4,6,10,16,22} 22 10 32).trans (by decide +kernel)
theorem C18 : cash [(22,10,32),(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,22}) (by decide +kernel) C16 F16
theorem T7_665 : sieve roster 1 [(22,10,32),(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,10,16} 16 10 26 ≤ 9 := (cost_basic {0,1,2,4,6,10,16} 16 10 26).trans (by decide +kernel)
theorem C19 : cash [(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F17
theorem F18 : fee56 {0,1,2,4,6,10,16,26} 26 6 32 ≤ 9 := (cost_basic {0,1,2,4,6,10,16,26} 26 6 32).trans (by decide +kernel)
theorem C20 : cash [(26,6,32),(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,26}) (by decide +kernel) C19 F18
theorem T7_669 : sieve roster 1 [(26,6,32),(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,6,10,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,10,16} 16 16 32).trans (by decide +kernel)
theorem C21 : cash [(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,6,10,16}) (by decide +kernel) C4 F19
theorem F20 : fee56 {0,1,2,4,6,10,16,32} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,16,32} 10 10 20).trans (by decide +kernel)
theorem C22 : cash [(10,10,20),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C21 F20
theorem T7_673 : sieve roster 1 [(10,10,20),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,6,10,16,32} 16 6 22 ≤ 8 := (cost_basic {0,1,2,4,6,10,16,32} 16 6 22).trans (by decide +kernel)
theorem C23 : cash [(16,6,22),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C21 F21
theorem T7_674 : sieve roster 1 [(16,6,22),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem C24 : cash [(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F22 : fee56 {0,1,2,4,6,10,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,6,10,16,32} 16 16 14).trans (by decide +kernel)
theorem C25 : cash [(16,16,14),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C24 F22
theorem T7_676 : sieve roster 1 [(16,16,14),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,6,10,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,6,10,16,32} 16 16 15).trans (by decide +kernel)
theorem C26 : cash [(16,16,15),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C24 F23
theorem T7_677 : sieve roster 1 [(16,16,15),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,6,10,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,6,10,16,32} 16 16 17).trans (by decide +kernel)
theorem C27 : cash [(16,16,17),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C24 F24
theorem T7_678 : sieve roster 1 [(16,16,17),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,6,10,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,6,10,16,32} 16 16 18).trans (by decide +kernel)
theorem C28 : cash [(16,16,18),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C24 F25
theorem T7_679 : sieve roster 1 [(16,16,18),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,6,10,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,6,10,16,32} 16 16 19).trans (by decide +kernel)
theorem C29 : cash [(16,16,19),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C24 F26
theorem T7_680 : sieve roster 1 [(16,16,19),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,6,10,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,6,10,16,32} 16 16 20).trans (by decide +kernel)
theorem C30 : cash [(16,16,20),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C21 F27
theorem T7_681 : sieve roster 1 [(16,16,20),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,6,10,16,32} 32 4 36 ≤ 8 := (cost_basic {0,1,2,4,6,10,16,32} 32 4 36).trans (by decide +kernel)
theorem C31 : cash [(32,4,36),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,32}) (by decide +kernel) C21 F28
theorem T7_684 : sieve roster 1 [(32,4,36),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem C32 : cash [(20,16,36),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F13
theorem F29 : fee56 {0,1,2,4,6,10,16,20,36} 36 20 56 ≤ 13 := (cost_basic {0,1,2,4,6,10,16,20,36} 36 20 56).trans (by decide +kernel)
theorem C33 : cash [(36,20,56),(20,16,36),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,16,20,36}) (by decide +kernel) C32 F29
theorem L8_157 : sieve roster 0 [(36,20,56),(20,16,36),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C33 (by decide +kernel)
theorem F30 : fee56 {0,1,2,4,6,10,16,20} 20 20 40 ≤ 12 := (cost_basic {0,1,2,4,6,10,16,20} 20 20 40).trans (by decide +kernel)
theorem C34 : cash [(20,20,40),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F30
theorem F31 : fee56 {0,1,2,4,6,10,16,20,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,6,10,16,20,40} 40 16 56).trans (by decide +kernel)
theorem C35 : cash [(40,16,56),(20,20,40),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,16,20,40}) (by decide +kernel) C34 F31
theorem L8_158 : sieve roster 0 [(40,16,56),(20,20,40),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C35 (by decide +kernel)
theorem T7_654 : sieve roster 1 [(16,16,32),(10,6,14),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,16,32}) (ds:=[0,1,2,4,6,10,14,16,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_659 : sieve roster 1 [(20,16,36),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,36}) (ds:=[0,1,2,4,6,10,16,20,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_157
theorem T7_660 : sieve roster 1 [(20,20,40),(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,40}) (ds:=[0,1,2,4,6,10,16,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_158
theorem T7_663 : sieve roster 1 [(20,20,40),(16,4,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,40}) (ds:=[0,1,2,4,6,10,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_666 : sieve roster 1 [(22,16,38),(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,22,38}) (ds:=[0,1,2,4,6,10,16,22,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_667 : sieve roster 1 [(22,22,44),(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,22,44}) (ds:=[0,1,2,4,6,10,16,22,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_668 : sieve roster 1 [(16,16,32),(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,26,32}) (ds:=[0,1,2,4,6,10,16,26,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_670 : sieve roster 1 [(26,10,36),(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,26,36}) (ds:=[0,1,2,4,6,10,16,26,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_671 : sieve roster 1 [(26,16,42),(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,26,42}) (ds:=[0,1,2,4,6,10,16,26,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_672 : sieve roster 1 [(26,26,52),(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,26,52}) (ds:=[0,1,2,4,6,10,16,26,52]) (mx:=52) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_675 : sieve roster 1 [(16,10,26),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,26,32}) (ds:=[0,1,2,4,6,10,16,26,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_682 : sieve roster 1 [(16,16,22),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,22,32}) (ds:=[0,1,2,4,6,10,16,22,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_683 : sieve roster 1 [(16,16,26),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,26,32}) (ds:=[0,1,2,4,6,10,16,26,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_685 : sieve roster 1 [(32,6,38),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,32,38}) (ds:=[0,1,2,4,6,10,16,32,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_686 : sieve roster 1 [(32,10,42),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,32,42}) (ds:=[0,1,2,4,6,10,16,32,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_687 : sieve roster 1 [(32,16,48),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,32,48}) (ds:=[0,1,2,4,6,10,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_688 : sieve roster 1 [(32,32,64),(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,32,64}) (ds:=[0,1,2,4,6,10,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_209 : sieve roster 2 [(10,6,14),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,16}) (ds:=[0,1,2,4,6,10,14,16]) (mx:=16) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_653
  · exact T7_654
theorem T6_211 : sieve roster 2 [(10,10,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20}) (ds:=[0,1,2,4,6,10,16,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,10,30),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_657
  · exact T7_658
  · exact T7_659
  · exact T7_660
theorem T6_213 : sieve roster 2 [(16,4,20),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20}) (ds:=[0,1,2,4,6,10,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_662
  · exact T7_663
theorem T6_214 : sieve roster 2 [(16,6,22),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,22}) (ds:=[0,1,2,4,6,10,16,22]) (mx:=22) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(22,10,32),(22,16,38),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_664
  · exact T7_665
  · exact T7_666
  · exact T7_667
theorem T6_215 : sieve roster 2 [(16,10,26),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,26}) (ds:=[0,1,2,4,6,10,16,26]) (mx:=26) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(26,6,32),(26,10,36),(26,16,42),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact T7_668
  · exact T7_669
  · exact T7_670
  · exact T7_671
  · exact T7_672
theorem T6_216 : sieve roster 2 [(16,16,32),(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,32}) (ds:=[0,1,2,4,6,10,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(16,6,22),(16,10,26),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,22),(16,16,26),(32,4,36),(32,6,38),(32,10,42),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_673
  · exact T7_674
  · exact T7_675
  · exact T7_676
  · exact T7_677
  · exact T7_678
  · exact T7_679
  · exact T7_680
  · exact T7_681
  · exact T7_682
  · exact T7_683
  · exact T7_684
  · exact T7_685
  · exact T7_686
  · exact T7_687
  · exact T7_688
theorem T5_66 : sieve roster 3 [(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16}) (ds:=[0,1,2,4,6,10,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(10,4,14),(10,6,12),(10,6,13),(10,6,14),(10,6,15),(10,10,20),(16,2,18),(16,4,20),(16,6,22),(16,10,26),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_205
  · exact T6_206
  · exact T6_207
  · exact T6_208
  · exact T6_209
  · exact T6_210
  · exact T6_211
  · exact T6_212
  · exact T6_213
  · exact T6_214
  · exact T6_215
  · exact T6_216
theorem row5_66 : sieve roster 3 [(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := T5_66
end GP66
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_112 : sieve roster 3 [(10,2,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := GP112.row5_112
theorem row5_120 : sieve roster 3 [(8,2,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP120.row5_120
theorem row5_123 : sieve roster 3 [(8,4,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP123.row5_123
theorem row5_127 : sieve roster 3 [(12,1,13),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP127.row5_127
theorem row5_34 : sieve roster 3 [(8,8,16),(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := GP34.row5_34
theorem row5_84 : sieve roster 3 [(8,8,16),(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := GP84.row5_84
theorem row5_92 : sieve roster 3 [(8,8,16),(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := GP92.row5_92
theorem row5_17 : sieve roster 3 [(9,6,15),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := GP17.row5_17
theorem row5_7 : sieve roster 3 [(10,5,15),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := GP7.row5_7
theorem row5_13 : sieve roster 3 [(8,8,16),(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := GP13.row5_13
theorem row5_99 : sieve roster 3 [(8,8,16),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := GP99.row5_99
theorem row5_137 : sieve roster 3 [(8,1,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP137.row5_137
theorem row5_136 : sieve roster 3 [(4,4,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP136.row5_136
theorem row5_142 : sieve roster 3 [(8,8,7),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP142.row5_142
theorem row5_125 : sieve roster 3 [(8,4,11),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP125.row5_125
theorem row5_62 : sieve roster 3 [(6,6,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := GP62.row5_62
theorem row5_71 : sieve roster 3 [(6,4,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP71.row5_71
theorem row5_74 : sieve roster 3 [(6,6,10),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP74.row5_74
theorem row5_124 : sieve roster 3 [(8,4,10),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP124.row5_124
theorem row5_50 : sieve roster 3 [(8,8,16),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := GP50.row5_50
theorem row5_57 : sieve roster 3 [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := GP57.row5_57
theorem row5_88 : sieve roster 3 [(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := GP88.row5_88
theorem row5_96 : sieve roster 3 [(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := GP96.row5_96
theorem row5_143 : sieve roster 3 [(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP143.row5_143
theorem row5_45 : sieve roster 3 [(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := GP45.row5_45
theorem row5_110 : sieve roster 3 [(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := GP110.row5_110
theorem row5_138 : sieve roster 3 [(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP138.row5_138
theorem row5_18 : sieve roster 3 [(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := GP18.row5_18
theorem row5_25 : sieve roster 3 [(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := GP25.row5_25
theorem row5_39 : sieve roster 3 [(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := GP39.row5_39
theorem row5_49 : sieve roster 3 [(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := GP49.row5_49
theorem row5_56 : sieve roster 3 [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := GP56.row5_56
theorem row5_87 : sieve roster 3 [(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := GP87.row5_87
theorem row5_95 : sieve roster 3 [(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := GP95.row5_95
theorem row5_8 : sieve roster 3 [(10,10,20),(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := GP8.row5_8
theorem row5_38 : sieve roster 3 [(9,5,14),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := GP38.row5_38
theorem row5_103 : sieve roster 3 [(9,8,17),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := GP103.row5_103
theorem row5_44 : sieve roster 3 [(10,4,14),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := GP44.row5_44
theorem row5_146 : sieve roster 3 [(16,1,17),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP146.row5_146
theorem row5_24 : sieve roster 3 [(12,2,14),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := GP24.row5_24
theorem row5_65 : sieve roster 3 [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := GP65.row5_65
theorem row5_144 : sieve roster 3 [(8,8,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP144.row5_144
theorem row5_66 : sieve roster 3 [(10,6,16),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := GP66.row5_66
#print axioms row5_66
end MF25.ChapterSix.Table56
end
