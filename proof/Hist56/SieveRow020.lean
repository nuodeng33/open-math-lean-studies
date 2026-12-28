module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow020.lean
section
namespace MF25.ChapterSix.Table56
namespace GP64
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,10} 10 2 12 ≤ 4 := (cost_cut {0,1,2,4,6,10} 10 2 12 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 10 10 20).trans (by decide +kernel)
theorem C2 : cash [(10,10,20),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F1
theorem T6_195 : sieve roster 2 [(10,10,20),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,6,10,12} 12 6 18 ≤ 8 := (cost_basic {0,1,2,4,6,10,12} 12 6 18).trans (by decide +kernel)
theorem C3 : cash [(12,6,18),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F2
theorem T6_196 : sieve roster 2 [(12,6,18),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,6} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C4 F3
theorem C6 : cash [(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C5 F0
theorem F4 : fee56 {0,1,2,4,6,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,6,10,12} 12 10 22).trans (by decide +kernel)
theorem C7 : cash [(12,10,22),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C6 F4
theorem T6_197 : sieve roster 2 [(12,10,22),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,6,10,12} 12 12 24).trans (by decide +kernel)
theorem C8 : cash [(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,6,10,12,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,6,10,12,24} 24 10 34).trans (by decide +kernel)
theorem C9 : cash [(24,10,34),(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C8 F6
theorem T7_624 : sieve roster 1 [(24,10,34),(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem C10 : cash [(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,12}) (by decide +kernel) C6 F5
theorem F7 : fee56 {0,1,2,4,6,10,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,6,10,12,24} 24 12 36).trans (by decide +kernel)
theorem C11 : cash [(24,12,36),(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,24}) (by decide +kernel) C10 F7
theorem T7_625 : sieve roster 1 [(24,12,36),(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem T7_626 : sieve roster 1 [(24,24,48),(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,48}) (ds:=[0,1,2,4,6,10,12,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_198 : sieve roster 2 [(12,12,24),(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24}) (ds:=[0,1,2,4,6,10,12,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_624
  · exact T7_625
  · exact T7_626
theorem T5_64 : sieve roster 3 [(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12}) (ds:=[0,1,2,4,6,10,12]) (mx:=12) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(12,6,18),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_195
  · exact T6_196
  · exact T6_197
  · exact T6_198
theorem row5_64 : sieve roster 3 [(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := T5_64
end GP64
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP75
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,12} 12 1 13 ≤ 3 := (cost_cut {0,1,2,4,6,12} 12 1 13 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,12,13} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,13} 12 12 24).trans (by decide +kernel)
theorem C2 : cash [(12,12,24),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,13}) (by decide +kernel) C1 F1
theorem T6_251 : sieve roster 2 [(12,12,24),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,6,12,13} 13 6 19 ≤ 8 := (cost_basic {0,1,2,4,6,12,13} 13 6 19).trans (by decide +kernel)
theorem C3 : cash [(13,6,19),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,13}) (by decide +kernel) C1 F2
theorem T6_252 : sieve roster 2 [(13,6,19),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,6} 6 6 12 ≤ 5 := (cost_packed {0,1,2,4,6} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C4 F3
theorem C6 : cash [(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C5 F0
theorem F4 : fee56 {0,1,2,4,6,12,13} 13 12 25 ≤ 9 := (cost_basic {0,1,2,4,6,12,13} 13 12 25).trans (by decide +kernel)
theorem C7 : cash [(13,12,25),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,13}) (by decide +kernel) C6 F4
theorem T6_253 : sieve roster 2 [(13,12,25),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,12,13} 13 13 26 ≤ 10 := (cost_basic {0,1,2,4,6,12,13} 13 13 26).trans (by decide +kernel)
theorem C8 : cash [(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,13}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,6,12,13,26} 26 12 38 ≤ 10 := (cost_basic {0,1,2,4,6,12,13,26} 26 12 38).trans (by decide +kernel)
theorem C9 : cash [(26,12,38),(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,13,26}) (by decide +kernel) C8 F6
theorem T7_820 : sieve roster 1 [(26,12,38),(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem C10 : cash [(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,13}) (by decide +kernel) C6 F5
theorem F7 : fee56 {0,1,2,4,6,12,13,26} 26 13 39 ≤ 11 := (cost_basic {0,1,2,4,6,12,13,26} 26 13 39).trans (by decide +kernel)
theorem C11 : cash [(26,13,39),(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,13,26}) (by decide +kernel) C10 F7
theorem T7_821 : sieve roster 1 [(26,13,39),(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem T7_822 : sieve roster 1 [(26,26,52),(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,13,26,52}) (ds:=[0,1,2,4,6,12,13,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_254 : sieve roster 2 [(13,13,26),(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,13,26}) (ds:=[0,1,2,4,6,12,13,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(26,12,38),(26,13,39),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_820
  · exact T7_821
  · exact T7_822
theorem T5_75 : sieve roster 3 [(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,13}) (ds:=[0,1,2,4,6,12,13]) (mx:=13) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(13,6,19),(13,12,25),(13,13,26)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_251
  · exact T6_252
  · exact T6_253
  · exact T6_254
theorem row5_75 : sieve roster 3 [(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_75
end GP75
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP102
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 1 9 ≤ 2 := (cost_cut {0,1,2,4,8} 8 1 9 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 6 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,9} 9 4 13 ≤ 6 := (cost_basic {0,1,2,4,8,9} 9 4 13).trans (by decide +kernel)
theorem C2 : cash [(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,9}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,9,13} 9 9 18 ≤ 8 := (cost_basic {0,1,2,4,8,9,13} 9 9 18).trans (by decide +kernel)
theorem C3 : cash [(9,9,18),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,13}) (by decide +kernel) C2 F2
theorem T6_369 : sieve roster 2 [(9,9,18),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,9,13} 13 8 21 ≤ 8 := (cost_basic {0,1,2,4,8,9,13} 13 8 21).trans (by decide +kernel)
theorem C4 : cash [(13,8,21),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,13}) (by decide +kernel) C2 F3
theorem T6_370 : sieve roster 2 [(13,8,21),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,9,13} 13 9 22 ≤ 9 := (cost_basic {0,1,2,4,8,9,13} 13 9 22).trans (by decide +kernel)
theorem C5 : cash [(13,9,22),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,13}) (by decide +kernel) C2 F4
theorem F5 : fee56 {0,1,2,4,8,9,13,22} 22 13 35 ≤ 11 := (cost_basic {0,1,2,4,8,9,13,22} 22 13 35).trans (by decide +kernel)
theorem C6 : cash [(22,13,35),(13,9,22),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,13,22}) (by decide +kernel) C5 F5
theorem T7_1316 : sieve roster 1 [(22,13,35),(13,9,22),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,9,13} 13 13 26 ≤ 10 := (cost_basic {0,1,2,4,8,9,13} 13 13 26).trans (by decide +kernel)
theorem C7 : cash [(13,13,26),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,13}) (by decide +kernel) C2 F6
theorem F7 : fee56 {0,1,2,4,8,9,13,26} 26 9 35 ≤ 10 := (cost_basic {0,1,2,4,8,9,13,26} 26 9 35).trans (by decide +kernel)
theorem C8 : cash [(26,9,35),(13,13,26),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,13,26}) (by decide +kernel) C7 F7
theorem T7_1318 : sieve roster 1 [(26,9,35),(13,13,26),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem T7_1317 : sieve roster 1 [(22,22,44),(13,9,22),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13,22,44}) (ds:=[0,1,2,4,8,9,13,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1319 : sieve roster 1 [(26,13,39),(13,13,26),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13,26,39}) (ds:=[0,1,2,4,8,9,13,26,39]) (mx:=39) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1320 : sieve roster 1 [(26,26,52),(13,13,26),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13,26,52}) (ds:=[0,1,2,4,8,9,13,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_371 : sieve roster 2 [(13,9,22),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13,22}) (ds:=[0,1,2,4,8,9,13,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,13,35),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1316
  · exact T7_1317
theorem T6_372 : sieve roster 2 [(13,13,26),(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13,26}) (ds:=[0,1,2,4,8,9,13,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(26,9,35),(26,13,39),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1318
  · exact T7_1319
  · exact T7_1320
theorem T5_102 : sieve roster 3 [(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,13}) (ds:=[0,1,2,4,8,9,13]) (mx:=13) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,9,18),(13,8,21),(13,9,22),(13,13,26)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_369
  · exact T6_370
  · exact T6_371
  · exact T6_372
theorem row5_102 : sieve roster 3 [(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := T5_102
end GP102
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP109
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10} 8 4 12 ≤ 5 := (cost_basic {0,1,2,4,8,10} 8 4 12).trans (by decide +kernel)
theorem C2 : cash [(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,10,12} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 10 10 20).trans (by decide +kernel)
theorem C3 : cash [(10,10,20),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C2 F2
theorem T6_401 : sieve roster 2 [(10,10,20),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10,12} 12 8 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,12} 12 8 20).trans (by decide +kernel)
theorem C4 : cash [(12,8,20),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C2 F3
theorem T6_402 : sieve roster 2 [(12,8,20),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,10} 8 4 12 ≤ 4 := (cost_packed {0,1,2,4,8,10} 8 4 12 0 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F4
theorem F5 : fee56 {0,1,2,4,8,10,12} 12 10 22 ≤ 9 := (cost_basic {0,1,2,4,8,10,12} 12 10 22).trans (by decide +kernel)
theorem C6 : cash [(12,10,22),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C5 F5
theorem T6_403 : sieve roster 2 [(12,10,22),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,10,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,8,10,12} 12 12 24).trans (by decide +kernel)
theorem C7 : cash [(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C2 F6
theorem F7 : fee56 {0,1,2,4,8,10,12,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,8,10,12,24} 24 10 34).trans (by decide +kernel)
theorem C8 : cash [(24,10,34),(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,24}) (by decide +kernel) C7 F7
theorem T7_1407 : sieve roster 1 [(24,10,34),(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem C9 : cash [(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,12}) (by decide +kernel) C5 F6
theorem F8 : fee56 {0,1,2,4,8,10,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,8,10,12,24} 24 12 36).trans (by decide +kernel)
theorem C10 : cash [(24,12,36),(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,24}) (by decide +kernel) C9 F8
theorem T7_1408 : sieve roster 1 [(24,12,36),(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem T7_1409 : sieve roster 1 [(24,24,48),(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24,48}) (ds:=[0,1,2,4,8,10,12,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_404 : sieve roster 2 [(12,12,24),(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,24}) (ds:=[0,1,2,4,8,10,12,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,10,34),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1407
  · exact T7_1408
  · exact T7_1409
theorem T5_109 : sieve roster 3 [(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12}) (ds:=[0,1,2,4,8,10,12]) (mx:=12) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,20),(12,8,20),(12,10,22),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_401
  · exact T6_402
  · exact T6_403
  · exact T6_404
theorem row5_109 : sieve roster 3 [(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_109
end GP109
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_64 : sieve roster 3 [(10,2,12),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := GP64.row5_64
theorem row5_75 : sieve roster 3 [(12,1,13),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP75.row5_75
theorem row5_102 : sieve roster 3 [(9,4,13),(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := GP102.row5_102
theorem row5_109 : sieve roster 3 [(8,4,12),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := GP109.row5_109
#print axioms row5_109
end MF25.ChapterSix.Table56
end
