module
public import Hist56.Cuts
public import Hist56.GuidedBundle021_0
import all Mathlib.Data.List.Sort

@[expose] public section

-- GuidedBundle021_1.lean
section
namespace MF25.ChapterSix.Table56
namespace GP88
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,8,16} 8 8 14 ≤ 7 := (cost_packed {0,1,2,4,6,8,16} 8 8 14 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,14),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,8,14,16} 16 14 30 ≤ 11 := (cost_basic {0,1,2,4,6,8,14,16} 16 14 30).trans (by decide +kernel)
theorem C2 : cash [(16,14,30),(8,8,14),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,16}) (by decide +kernel) C1 F1
theorem T7_1219 : sieve roster 1 [(16,14,30),(8,8,14),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,4,6,8,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 15).trans (by decide +kernel)
theorem C4 : cash [(16,16,15),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F2
theorem T7_1229 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,6,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C5 : cash [(16,16,17),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F3
theorem T7_1230 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C6 : cash [(16,16,18),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F4
theorem T7_1231 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,8,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 20).trans (by decide +kernel)
theorem C7 : cash [(16,16,20),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F5
theorem T7_1232 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem L8_302 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem T7_1218 : sieve roster 1 [(16,16,32),(8,6,14),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16,32}) (ds:=[0,1,2,4,6,8,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1220 : sieve roster 1 [(16,16,32),(8,8,14),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16,32}) (ds:=[0,1,2,4,6,8,14,16,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1221 : sieve roster 1 [(20,20,40),(16,4,20),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,20,40}) (ds:=[0,1,2,4,6,8,16,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1222 : sieve roster 1 [(22,16,38),(16,6,22),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,38}) (ds:=[0,1,2,4,6,8,16,22,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1223 : sieve roster 1 [(22,22,44),(16,6,22),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,44}) (ds:=[0,1,2,4,6,8,16,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1224 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1225 : sieve roster 1 [(24,8,32),(16,8,24),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1226 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,40}) (ds:=[0,1,2,4,6,8,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1227 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,48}) (ds:=[0,1,2,4,6,8,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1228 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1233 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,32}) (ds:=[0,1,2,4,6,8,16,22,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1234 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_302
theorem T7_1235 : sieve roster 1 [(32,6,38),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,38}) (ds:=[0,1,2,4,6,8,16,32,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1236 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,40}) (ds:=[0,1,2,4,6,8,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1237 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,48}) (ds:=[0,1,2,4,6,8,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1238 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,64}) (ds:=[0,1,2,4,6,8,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_331 : sieve roster 2 [(8,6,14),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16}) (ds:=[0,1,2,4,6,8,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1218
theorem T6_332 : sieve roster 2 [(8,8,14),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16}) (ds:=[0,1,2,4,6,8,14,16]) (mx:=16) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1219
  · exact T7_1220
theorem T6_333 : sieve roster 2 [(16,4,20),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,20}) (ds:=[0,1,2,4,6,8,16,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1221
theorem T6_334 : sieve roster 2 [(16,6,22),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22}) (ds:=[0,1,2,4,6,8,16,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,16,38),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1222
  · exact T7_1223
theorem T6_335 : sieve roster 2 [(16,8,24),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24}) (ds:=[0,1,2,4,6,8,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,8,32),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1224
  · exact T7_1225
  · exact T7_1226
  · exact T7_1227
theorem T6_336 : sieve roster 2 [(16,16,32),(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32}) (ds:=[0,1,2,4,6,8,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,15),(16,16,17),(16,16,18),(16,16,20),(16,16,22),(16,16,24),(32,6,38),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1228
  · exact T7_1229
  · exact T7_1230
  · exact T7_1231
  · exact T7_1232
  · exact T7_1233
  · exact T7_1234
  · exact T7_1235
  · exact T7_1236
  · exact T7_1237
  · exact T7_1238
theorem T5_88 : sieve roster 3 [(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16}) (ds:=[0,1,2,4,6,8,16]) (mx:=16) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,6,14),(8,8,14),(16,4,20),(16,6,22),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_331
  · exact T6_332
  · exact T6_333
  · exact T6_334
  · exact T6_335
  · exact T6_336
theorem row5_88 : sieve roster 3 [(8,8,16),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := T5_88
end GP88
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP96
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,8,16} 8 8 14 ≤ 7 := (cost_packed {0,1,2,4,6,8,16} 8 8 14 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,14),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,8,14,16} 16 14 30 ≤ 11 := (cost_basic {0,1,2,4,6,8,14,16} 16 14 30).trans (by decide +kernel)
theorem C2 : cash [(16,14,30),(8,8,14),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,16}) (by decide +kernel) C1 F1
theorem T7_1274 : sieve roster 1 [(16,14,30),(8,8,14),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,4,6,8,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 15).trans (by decide +kernel)
theorem C4 : cash [(16,16,15),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F2
theorem T7_1284 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,6,8,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 17).trans (by decide +kernel)
theorem C5 : cash [(16,16,17),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F3
theorem T7_1285 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,8,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 18).trans (by decide +kernel)
theorem C6 : cash [(16,16,18),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F4
theorem T7_1286 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,8,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,6,8,16,32} 16 16 20).trans (by decide +kernel)
theorem C7 : cash [(16,16,20),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,16,32}) (by decide +kernel) C3 F5
theorem T7_1287 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem L8_321 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem T7_1273 : sieve roster 1 [(16,16,32),(8,6,14),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16,32}) (ds:=[0,1,2,4,6,8,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1275 : sieve roster 1 [(16,16,32),(8,8,14),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16,32}) (ds:=[0,1,2,4,6,8,14,16,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1276 : sieve roster 1 [(20,20,40),(16,4,20),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,20,40}) (ds:=[0,1,2,4,6,8,16,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1277 : sieve roster 1 [(22,16,38),(16,6,22),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,38}) (ds:=[0,1,2,4,6,8,16,22,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1278 : sieve roster 1 [(22,22,44),(16,6,22),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,44}) (ds:=[0,1,2,4,6,8,16,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1279 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1280 : sieve roster 1 [(24,8,32),(16,8,24),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1281 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,40}) (ds:=[0,1,2,4,6,8,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1282 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,48}) (ds:=[0,1,2,4,6,8,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1283 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1288 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22,32}) (ds:=[0,1,2,4,6,8,16,22,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1289 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,32}) (ds:=[0,1,2,4,6,8,16,24,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_321
theorem T7_1290 : sieve roster 1 [(32,6,38),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,38}) (ds:=[0,1,2,4,6,8,16,32,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1291 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,40}) (ds:=[0,1,2,4,6,8,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1292 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,48}) (ds:=[0,1,2,4,6,8,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1293 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,64}) (ds:=[0,1,2,4,6,8,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_353 : sieve roster 2 [(8,6,14),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16}) (ds:=[0,1,2,4,6,8,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1273
theorem T6_354 : sieve roster 2 [(8,8,14),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,16}) (ds:=[0,1,2,4,6,8,14,16]) (mx:=16) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1274
  · exact T7_1275
theorem T6_355 : sieve roster 2 [(16,4,20),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,20}) (ds:=[0,1,2,4,6,8,16,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1276
theorem T6_356 : sieve roster 2 [(16,6,22),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,22}) (ds:=[0,1,2,4,6,8,16,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,16,38),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1277
  · exact T7_1278
theorem T6_357 : sieve roster 2 [(16,8,24),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24}) (ds:=[0,1,2,4,6,8,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,8,32),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1279
  · exact T7_1280
  · exact T7_1281
  · exact T7_1282
theorem T6_358 : sieve roster 2 [(16,16,32),(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32}) (ds:=[0,1,2,4,6,8,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,15),(16,16,17),(16,16,18),(16,16,20),(16,16,22),(16,16,24),(32,6,38),(32,8,40),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1283
  · exact T7_1284
  · exact T7_1285
  · exact T7_1286
  · exact T7_1287
  · exact T7_1288
  · exact T7_1289
  · exact T7_1290
  · exact T7_1291
  · exact T7_1292
  · exact T7_1293
theorem T5_96 : sieve roster 3 [(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16}) (ds:=[0,1,2,4,6,8,16]) (mx:=16) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,6,14),(8,8,14),(16,4,20),(16,6,22),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_353
  · exact T6_354
  · exact T6_355
  · exact T6_356
  · exact T6_357
  · exact T6_358
theorem row5_96 : sieve roster 3 [(8,8,16),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := T5_96
end GP96
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP143
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16} 8 8 9 ≤ 3 := (cost_packed {0,1,2,4,8,16} 8 8 9 0 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,9,16} 9 8 17 ≤ 7 := (cost_basic {0,1,2,4,8,9,16} 9 8 17).trans (by decide +kernel)
theorem C2 : cash [(9,8,17),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F1
theorem T6_612 : sieve roster 2 [(9,8,17),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,9,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,9,16} 16 4 20).trans (by decide +kernel)
theorem C3 : cash [(16,4,20),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F2
theorem T6_614 : sieve roster 2 [(16,4,20),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,9,16} 9 9 18 ≤ 8 := (cost_basic {0,1,2,4,8,9,16} 9 9 18).trans (by decide +kernel)
theorem C4 : cash [(9,9,18),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,9,16,18} 18 16 34 ≤ 11 := (cost_basic {0,1,2,4,8,9,16,18} 18 16 34).trans (by decide +kernel)
theorem C5 : cash [(18,16,34),(9,9,18),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,18}) (by decide +kernel) C4 F4
theorem T7_2260 : sieve roster 1 [(18,16,34),(9,9,18),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,9,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,9,16} 16 8 24).trans (by decide +kernel)
theorem C6 : cash [(16,8,24),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,9,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,8,9,16,24} 24 16 40).trans (by decide +kernel)
theorem C7 : cash [(24,16,40),(16,8,24),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,24}) (by decide +kernel) C6 F6
theorem T7_2263 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,9,16} 16 9 25 ≤ 9 := (cost_basic {0,1,2,4,8,9,16} 16 9 25).trans (by decide +kernel)
theorem C8 : cash [(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F7
theorem F8 : fee56 {0,1,2,4,8,9,16,25} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,9,16,25} 16 16 32).trans (by decide +kernel)
theorem C9 : cash [(16,16,32),(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,25}) (by decide +kernel) C8 F8
theorem T7_2265 : sieve roster 1 [(16,16,32),(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,9,16,25} 25 9 34 ≤ 10 := (cost_basic {0,1,2,4,8,9,16,25} 25 9 34).trans (by decide +kernel)
theorem C10 : cash [(25,9,34),(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,25}) (by decide +kernel) C8 F9
theorem T7_2266 : sieve roster 1 [(25,9,34),(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,9,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,9,16} 16 16 32).trans (by decide +kernel)
theorem C11 : cash [(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,9,16}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,8,9,16,32} 16 9 25 ≤ 9 := (cost_basic {0,1,2,4,8,9,16,32} 16 9 25).trans (by decide +kernel)
theorem C12 : cash [(16,9,25),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C11 F11
theorem T7_2269 : sieve roster 1 [(16,9,25),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,8,9,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 15).trans (by decide +kernel)
theorem C14 : cash [(16,16,15),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C13 F12
theorem T7_2270 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,9,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 17).trans (by decide +kernel)
theorem C15 : cash [(16,16,17),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C13 F13
theorem T7_2271 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,9,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 18).trans (by decide +kernel)
theorem C16 : cash [(16,16,18),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C13 F14
theorem T7_2272 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,9,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 20).trans (by decide +kernel)
theorem C17 : cash [(16,16,20),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C13 F15
theorem T7_2273 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,9,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,9,16,32} 16 16 24).trans (by decide +kernel)
theorem C18 : cash [(16,16,24),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C11 F16
theorem T7_2274 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,9,16,32} 32 8 40 ≤ 9 := (cost_basic {0,1,2,4,8,9,16,32} 32 8 40).trans (by decide +kernel)
theorem C19 : cash [(32,8,40),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,16,32}) (by decide +kernel) C11 F17
theorem T7_2276 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem T7_2261 : sieve roster 1 [(18,18,36),(9,9,18),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,18,36}) (ds:=[0,1,2,4,8,9,16,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2264 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,24,48}) (ds:=[0,1,2,4,8,9,16,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2267 : sieve roster 1 [(25,16,41),(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,25,41}) (ds:=[0,1,2,4,8,9,16,25,41]) (mx:=41) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2268 : sieve roster 1 [(25,25,50),(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,25,50}) (ds:=[0,1,2,4,8,9,16,25,50]) (mx:=50) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2275 : sieve roster 1 [(16,16,25),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,25,32}) (ds:=[0,1,2,4,8,9,16,25,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2277 : sieve roster 1 [(32,9,41),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,41}) (ds:=[0,1,2,4,8,9,16,32,41]) (mx:=41) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2278 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,48}) (ds:=[0,1,2,4,8,9,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2279 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32,64}) (ds:=[0,1,2,4,8,9,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_613 : sieve roster 2 [(9,9,18),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,18}) (ds:=[0,1,2,4,8,9,16,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2260
  · exact T7_2261
theorem T6_615 : sieve roster 2 [(16,8,24),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,24}) (ds:=[0,1,2,4,8,9,16,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2263
  · exact T7_2264
theorem T6_616 : sieve roster 2 [(16,9,25),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,25}) (ds:=[0,1,2,4,8,9,16,25]) (mx:=25) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(25,9,34),(25,16,41),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2265
  · exact T7_2266
  · exact T7_2267
  · exact T7_2268
theorem T6_617 : sieve roster 2 [(16,16,32),(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16,32}) (ds:=[0,1,2,4,8,9,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,9,25),(16,16,15),(16,16,17),(16,16,18),(16,16,20),(16,16,24),(16,16,25),(32,8,40),(32,9,41),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2269
  · exact T7_2270
  · exact T7_2271
  · exact T7_2272
  · exact T7_2273
  · exact T7_2274
  · exact T7_2275
  · exact T7_2276
  · exact T7_2277
  · exact T7_2278
  · exact T7_2279
theorem T5_143 : sieve roster 3 [(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,16}) (ds:=[0,1,2,4,8,9,16]) (mx:=16) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,8,17),(9,9,18),(16,4,20),(16,8,24),(16,9,25),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_612
  · exact T6_613
  · exact T6_614
  · exact T6_615
  · exact T6_616
  · exact T6_617
theorem row5_143 : sieve roster 3 [(8,8,9),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_143
end GP143
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP45
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5,10,15} 10 5 13 ≤ 6 := (cost_forced {0,1,2,4,5,10,15} 10 5 13).trans (by decide +kernel)
theorem C1 : cash [(10,5,13),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,10,15}) (by decide +kernel) C0 F0
theorem T6_131 : sieve roster 2 [(10,5,13),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,5,10,15,30} 15 15 16 ≤ 6 := (cost_forced {0,1,2,4,5,10,15,30} 15 15 16).trans (by decide +kernel)
theorem C3 : cash [(15,15,16),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,10,15,30}) (by decide +kernel) C2 F1
theorem T7_439 : sieve roster 1 [(15,15,16),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,5,10,15,30} 15 15 17 ≤ 7 := (cost_forced {0,1,2,4,5,10,15,30} 15 15 17).trans (by decide +kernel)
theorem C4 : cash [(15,15,17),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,10,15,30}) (by decide +kernel) C2 F2
theorem T7_440 : sieve roster 1 [(15,15,17),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,5,10,15,30} 15 15 18 ≤ 7 := (cost_forced {0,1,2,4,5,10,15,30} 15 15 18).trans (by decide +kernel)
theorem C5 : cash [(15,15,18),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,10,15,30}) (by decide +kernel) C2 F3
theorem T7_441 : sieve roster 1 [(15,15,18),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,5,10,15,30} 15 15 19 ≤ 8 := (cost_forced {0,1,2,4,5,10,15,30} 15 15 19).trans (by decide +kernel)
theorem C6 : cash [(15,15,19),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,10,15,30}) (by decide +kernel) C2 F4
theorem T7_442 : sieve roster 1 [(15,15,19),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem T7_428 : sieve roster 1 [(15,15,30),(10,5,14),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,15,30}) (ds:=[0,1,2,4,5,10,14,15,30]) (mx:=30) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_429 : sieve roster 1 [(20,15,35),(10,10,20),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,35}) (ds:=[0,1,2,4,5,10,15,20,35]) (mx:=35) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_430 : sieve roster 1 [(20,20,40),(10,10,20),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,40}) (ds:=[0,1,2,4,5,10,15,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_431 : sieve roster 1 [(19,19,38),(15,4,19),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,19,38}) (ds:=[0,1,2,4,5,10,15,19,38]) (mx:=38) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_432 : sieve roster 1 [(20,15,35),(15,5,20),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,35}) (ds:=[0,1,2,4,5,10,15,20,35]) (mx:=35) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_433 : sieve roster 1 [(20,20,40),(15,5,20),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,40}) (ds:=[0,1,2,4,5,10,15,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_434 : sieve roster 1 [(15,15,30),(15,10,25),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,25,30}) (ds:=[0,1,2,4,5,10,15,25,30]) (mx:=30) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_435 : sieve roster 1 [(25,10,35),(15,10,25),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,25,35}) (ds:=[0,1,2,4,5,10,15,25,35]) (mx:=35) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_436 : sieve roster 1 [(25,15,40),(15,10,25),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,25,40}) (ds:=[0,1,2,4,5,10,15,25,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_437 : sieve roster 1 [(25,25,50),(15,10,25),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,25,50}) (ds:=[0,1,2,4,5,10,15,25,50]) (mx:=50) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_438 : sieve roster 1 [(15,10,25),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,25,30}) (ds:=[0,1,2,4,5,10,15,25,30]) (mx:=30) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_443 : sieve roster 1 [(15,15,20),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20,30}) (ds:=[0,1,2,4,5,10,15,20,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_444 : sieve roster 1 [(15,15,25),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,25,30}) (ds:=[0,1,2,4,5,10,15,25,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_445 : sieve roster 1 [(30,5,35),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,30,35}) (ds:=[0,1,2,4,5,10,15,30,35]) (mx:=35) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_446 : sieve roster 1 [(30,10,40),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,30,40}) (ds:=[0,1,2,4,5,10,15,30,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_447 : sieve roster 1 [(30,15,45),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,30,45}) (ds:=[0,1,2,4,5,10,15,30,45]) (mx:=45) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_448 : sieve roster 1 [(30,30,60),(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,30,60}) (ds:=[0,1,2,4,5,10,15,30,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_132 : sieve roster 2 [(10,5,14),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,14,15}) (ds:=[0,1,2,4,5,10,14,15]) (mx:=15) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_428
theorem T6_133 : sieve roster 2 [(10,10,20),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20}) (ds:=[0,1,2,4,5,10,15,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,15,35),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_429
  · exact T7_430
theorem T6_134 : sieve roster 2 [(15,4,19),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,19}) (ds:=[0,1,2,4,5,10,15,19]) (mx:=19) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(19,19,38)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_431
theorem T6_135 : sieve roster 2 [(15,5,20),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,20}) (ds:=[0,1,2,4,5,10,15,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,15,35),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_432
  · exact T7_433
theorem T6_136 : sieve roster 2 [(15,10,25),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,25}) (ds:=[0,1,2,4,5,10,15,25]) (mx:=25) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30),(25,10,35),(25,15,40),(25,25,50)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_434
  · exact T7_435
  · exact T7_436
  · exact T7_437
theorem T6_137 : sieve roster 2 [(15,15,30),(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15,30}) (ds:=[0,1,2,4,5,10,15,30]) (mx:=30) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,10,25),(15,15,16),(15,15,17),(15,15,18),(15,15,19),(15,15,20),(15,15,25),(30,5,35),(30,10,40),(30,15,45),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_438
  · exact T7_439
  · exact T7_440
  · exact T7_441
  · exact T7_442
  · exact T7_443
  · exact T7_444
  · exact T7_445
  · exact T7_446
  · exact T7_447
  · exact T7_448
theorem T5_45 : sieve roster 3 [(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10,15}) (ds:=[0,1,2,4,5,10,15]) (mx:=15) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,5,13),(10,5,14),(10,10,20),(15,4,19),(15,5,20),(15,10,25),(15,15,30)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_131
  · exact T6_132
  · exact T6_133
  · exact T6_134
  · exact T6_135
  · exact T6_136
  · exact T6_137
theorem row5_45 : sieve roster 3 [(10,5,15),(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := T5_45
end GP45
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP110
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10} 8 8 16 ≤ 6 := (cost_basic {0,1,2,4,8,10} 8 8 16).trans (by decide +kernel)
theorem C2 : cash [(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,10,16} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,16} 10 8 18).trans (by decide +kernel)
theorem C3 : cash [(10,8,18),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C2 F2
theorem T6_405 : sieve roster 2 [(10,8,18),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10} 8 8 16 ≤ 5 := (cost_packed {0,1,2,4,8,10} 8 8 16 0 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,10,16} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,16} 10 10 20).trans (by decide +kernel)
theorem C5 : cash [(10,10,20),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C4 F4
theorem T6_406 : sieve roster 2 [(10,10,20),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,10,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,10,16} 16 4 20).trans (by decide +kernel)
theorem C6 : cash [(16,4,20),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C2 F5
theorem T6_407 : sieve roster 2 [(16,4,20),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,10,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,10,16} 16 8 24).trans (by decide +kernel)
theorem C7 : cash [(16,8,24),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C4 F6
theorem T6_408 : sieve roster 2 [(16,8,24),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,10,16} 16 10 26 ≤ 9 := (cost_basic {0,1,2,4,8,10,16} 16 10 26).trans (by decide +kernel)
theorem C8 : cash [(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C2 F7
theorem F8 : fee56 {0,1,2,4,8,10,16,26} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,26} 16 16 32).trans (by decide +kernel)
theorem C9 : cash [(16,16,32),(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,26}) (by decide +kernel) C8 F8
theorem T7_1416 : sieve roster 1 [(16,16,32),(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,10,16,26} 26 10 36 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,26} 26 10 36).trans (by decide +kernel)
theorem C10 : cash [(26,10,36),(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,26}) (by decide +kernel) C8 F9
theorem T7_1417 : sieve roster 1 [(26,10,36),(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem C11 : cash [(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C4 F7
theorem F10 : fee56 {0,1,2,4,8,10,16,26} 26 16 42 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,26} 26 16 42).trans (by decide +kernel)
theorem C12 : cash [(26,16,42),(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,26}) (by decide +kernel) C11 F10
theorem T7_1418 : sieve roster 1 [(26,16,42),(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,10,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16} 16 16 32).trans (by decide +kernel)
theorem C13 : cash [(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C2 F11
theorem F12 : fee56 {0,1,2,4,8,10,16,32} 16 10 26 ≤ 9 := (cost_basic {0,1,2,4,8,10,16,32} 16 10 26).trans (by decide +kernel)
theorem C14 : cash [(16,10,26),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F12
theorem T7_1420 : sieve roster 1 [(16,10,26),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem C15 : cash [(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F13 : fee56 {0,1,2,4,8,10,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 15).trans (by decide +kernel)
theorem C16 : cash [(16,16,15),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C15 F13
theorem T7_1421 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,10,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 17).trans (by decide +kernel)
theorem C17 : cash [(16,16,17),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C15 F14
theorem T7_1422 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,10,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 18).trans (by decide +kernel)
theorem C18 : cash [(16,16,18),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C15 F15
theorem T7_1423 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,10,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 19).trans (by decide +kernel)
theorem C19 : cash [(16,16,19),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C15 F16
theorem T7_1424 : sieve roster 1 [(16,16,19),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,10,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 20).trans (by decide +kernel)
theorem C20 : cash [(16,16,20),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C15 F17
theorem T7_1425 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,10,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 24).trans (by decide +kernel)
theorem C21 : cash [(16,16,24),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F18
theorem T7_1426 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem C22 : cash [(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C4 F11
theorem F19 : fee56 {0,1,2,4,8,10,16,32} 16 16 26 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 16 16 26).trans (by decide +kernel)
theorem C23 : cash [(16,16,26),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C22 F19
theorem T7_1427 : sieve roster 1 [(16,16,26),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,10,16,32} 32 8 40 ≤ 9 := (cost_basic {0,1,2,4,8,10,16,32} 32 8 40).trans (by decide +kernel)
theorem C24 : cash [(32,8,40),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F20
theorem T7_1428 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F21 : fee56 {0,1,2,4,8,10,16,32} 32 10 42 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,32} 32 10 42).trans (by decide +kernel)
theorem C25 : cash [(32,10,42),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C22 F21
theorem T7_1429 : sieve roster 1 [(32,10,42),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem T7_1419 : sieve roster 1 [(26,26,52),(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,52}) (ds:=[0,1,2,4,8,10,16,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1430 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,48}) (ds:=[0,1,2,4,8,10,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1431 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,64}) (ds:=[0,1,2,4,8,10,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_409 : sieve roster 2 [(16,10,26),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26}) (ds:=[0,1,2,4,8,10,16,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(26,10,36),(26,16,42),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1416
  · exact T7_1417
  · exact T7_1418
  · exact T7_1419
theorem T6_410 : sieve roster 2 [(16,16,32),(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32}) (ds:=[0,1,2,4,8,10,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,10,26),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,24),(16,16,26),(32,8,40),(32,10,42),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1420
  · exact T7_1421
  · exact T7_1422
  · exact T7_1423
  · exact T7_1424
  · exact T7_1425
  · exact T7_1426
  · exact T7_1427
  · exact T7_1428
  · exact T7_1429
  · exact T7_1430
  · exact T7_1431
theorem T5_110 : sieve roster 3 [(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16}) (ds:=[0,1,2,4,8,10,16]) (mx:=16) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,8,18),(10,10,20),(16,4,20),(16,8,24),(16,10,26),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_405
  · exact T6_406
  · exact T6_407
  · exact T6_408
  · exact T6_409
  · exact T6_410
theorem row5_110 : sieve roster 3 [(8,8,16),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_110
end GP110
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP138
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8,16} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10,16} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,16} 10 8 18).trans (by decide +kernel)
theorem C2 : cash [(10,8,18),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F1
theorem T6_583 : sieve roster 2 [(10,8,18),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,10,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,10,16} 16 4 20).trans (by decide +kernel)
theorem C3 : cash [(16,4,20),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F2
theorem T6_585 : sieve roster 2 [(16,4,20),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,10,16} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10,16} 10 10 20).trans (by decide +kernel)
theorem C4 : cash [(10,10,20),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F3
theorem F4 : fee56 {0,1,2,4,8,10,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,20} 20 16 36).trans (by decide +kernel)
theorem C5 : cash [(20,16,36),(10,10,20),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C4 F4
theorem T7_2164 : sieve roster 1 [(20,16,36),(10,10,20),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,10,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,10,16} 16 8 24).trans (by decide +kernel)
theorem C6 : cash [(16,8,24),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F5
theorem F6 : fee56 {0,1,2,4,8,10,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,24} 24 16 40).trans (by decide +kernel)
theorem C7 : cash [(24,16,40),(16,8,24),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,24}) (by decide +kernel) C6 F6
theorem T7_2167 : sieve roster 1 [(24,16,40),(16,8,24),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,10,16} 16 10 26 ≤ 9 := (cost_basic {0,1,2,4,8,10,16} 16 10 26).trans (by decide +kernel)
theorem C8 : cash [(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F7
theorem F8 : fee56 {0,1,2,4,8,10,16,26} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,26} 16 16 32).trans (by decide +kernel)
theorem C9 : cash [(16,16,32),(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,26}) (by decide +kernel) C8 F8
theorem T7_2169 : sieve roster 1 [(16,16,32),(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,10,16,26} 26 10 36 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,26} 26 10 36).trans (by decide +kernel)
theorem C10 : cash [(26,10,36),(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,26}) (by decide +kernel) C8 F9
theorem T7_2170 : sieve roster 1 [(26,10,36),(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,10,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16} 16 16 32).trans (by decide +kernel)
theorem C11 : cash [(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,16}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,8,10,16,32} 16 10 26 ≤ 9 := (cost_basic {0,1,2,4,8,10,16,32} 16 10 26).trans (by decide +kernel)
theorem C12 : cash [(16,10,26),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C11 F11
theorem T7_2173 : sieve roster 1 [(16,10,26),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,4,8,10,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 15).trans (by decide +kernel)
theorem C14 : cash [(16,16,15),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F12
theorem T7_2174 : sieve roster 1 [(16,16,15),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,10,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 17).trans (by decide +kernel)
theorem C15 : cash [(16,16,17),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F13
theorem T7_2175 : sieve roster 1 [(16,16,17),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,10,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 18).trans (by decide +kernel)
theorem C16 : cash [(16,16,18),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F14
theorem T7_2176 : sieve roster 1 [(16,16,18),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,8,10,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 19).trans (by decide +kernel)
theorem C17 : cash [(16,16,19),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F15
theorem T7_2177 : sieve roster 1 [(16,16,19),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,10,16,32} 16 16 20 ≤ 8 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 20).trans (by decide +kernel)
theorem C18 : cash [(16,16,20),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C13 F16
theorem T7_2178 : sieve roster 1 [(16,16,20),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,8,10,16,32} 16 16 24 ≤ 9 := (cost_forced {0,1,2,4,8,10,16,32} 16 16 24).trans (by decide +kernel)
theorem C19 : cash [(16,16,24),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C11 F17
theorem T7_2179 : sieve roster 1 [(16,16,24),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,10,16,32} 32 8 40 ≤ 9 := (cost_basic {0,1,2,4,8,10,16,32} 32 8 40).trans (by decide +kernel)
theorem C20 : cash [(32,8,40),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,32}) (by decide +kernel) C11 F18
theorem T7_2181 : sieve roster 1 [(32,8,40),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem T7_2165 : sieve roster 1 [(20,20,40),(10,10,20),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,40}) (ds:=[0,1,2,4,8,10,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2168 : sieve roster 1 [(24,24,48),(16,8,24),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24,48}) (ds:=[0,1,2,4,8,10,16,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2171 : sieve roster 1 [(26,16,42),(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,42}) (ds:=[0,1,2,4,8,10,16,26,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2172 : sieve roster 1 [(26,26,52),(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,52}) (ds:=[0,1,2,4,8,10,16,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2180 : sieve roster 1 [(16,16,26),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26,32}) (ds:=[0,1,2,4,8,10,16,26,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2182 : sieve roster 1 [(32,10,42),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,42}) (ds:=[0,1,2,4,8,10,16,32,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2183 : sieve roster 1 [(32,16,48),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,48}) (ds:=[0,1,2,4,8,10,16,32,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2184 : sieve roster 1 [(32,32,64),(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32,64}) (ds:=[0,1,2,4,8,10,16,32,64]) (mx:=64) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_584 : sieve roster 2 [(10,10,20),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20}) (ds:=[0,1,2,4,8,10,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2164
  · exact T7_2165
theorem T6_586 : sieve roster 2 [(16,8,24),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,24}) (ds:=[0,1,2,4,8,10,16,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2167
  · exact T7_2168
theorem T6_587 : sieve roster 2 [(16,10,26),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,26}) (ds:=[0,1,2,4,8,10,16,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(26,10,36),(26,16,42),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2169
  · exact T7_2170
  · exact T7_2171
  · exact T7_2172
theorem T6_588 : sieve roster 2 [(16,16,32),(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,32}) (ds:=[0,1,2,4,8,10,16,32]) (mx:=32) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,10,26),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,24),(16,16,26),(32,8,40),(32,10,42),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2173
  · exact T7_2174
  · exact T7_2175
  · exact T7_2176
  · exact T7_2177
  · exact T7_2178
  · exact T7_2179
  · exact T7_2180
  · exact T7_2181
  · exact T7_2182
  · exact T7_2183
  · exact T7_2184
theorem T5_138 : sieve roster 3 [(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16}) (ds:=[0,1,2,4,8,10,16]) (mx:=16) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,8,18),(10,10,20),(16,4,20),(16,8,24),(16,10,26),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_583
  · exact T6_584
  · exact T6_585
  · exact T6_586
  · exact T6_587
  · exact T6_588
theorem row5_138 : sieve roster 3 [(8,2,10),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_138
end GP138
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP18
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,6,9,18} 18 3 21 ≤ 6 := (cost_cut {0,1,2,3,6,9,18} 18 3 21 6 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(18,3,21),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,9,18}) (by decide +kernel) C0 F0
theorem T6_41 : sieve roster 2 [(18,3,21),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,3,6,9,18} 9 9 15 ≤ 7 := (cost_packed {0,1,2,3,6,9,18} 9 9 15 12 (by decide +kernel)).trans (by decide +kernel)
theorem C2 : cash [(9,9,15),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,6,9,18}) (by decide +kernel) C0 F1
theorem F2 : fee56 {0,1,2,3,6,9,15,18} 18 15 33 ≤ 11 := (cost_basic {0,1,2,3,6,9,15,18} 18 15 33).trans (by decide +kernel)
theorem C3 : cash [(18,15,33),(9,9,15),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,9,15,18}) (by decide +kernel) C2 F2
theorem T7_88 : sieve roster 1 [(18,15,33),(9,9,15),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,3,6,9,18,36} 18 18 15 ≤ 5 := (cost_forced {0,1,2,3,6,9,18,36} 18 18 15).trans (by decide +kernel)
theorem C5 : cash [(18,18,15),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,9,18,36}) (by decide +kernel) C4 F3
theorem T7_98 : sieve roster 1 [(18,18,15),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,3,6,9,18,36} 18 18 16 ≤ 5 := (cost_forced {0,1,2,3,6,9,18,36} 18 18 16).trans (by decide +kernel)
theorem C6 : cash [(18,18,16),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,9,18,36}) (by decide +kernel) C4 F4
theorem T7_99 : sieve roster 1 [(18,18,16),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,3,6,9,18,36} 18 18 17 ≤ 5 := (cost_forced {0,1,2,3,6,9,18,36} 18 18 17).trans (by decide +kernel)
theorem C7 : cash [(18,18,17),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,9,18,36}) (by decide +kernel) C4 F5
theorem T7_100 : sieve roster 1 [(18,18,17),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,3,6,9,18,36} 18 18 19 ≤ 6 := (cost_forced {0,1,2,3,6,9,18,36} 18 18 19).trans (by decide +kernel)
theorem C8 : cash [(18,18,19),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,9,18,36}) (by decide +kernel) C4 F6
theorem T7_101 : sieve roster 1 [(18,18,19),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,3,6,9,18,36} 18 18 20 ≤ 7 := (cost_forced {0,1,2,3,6,9,18,36} 18 18 20).trans (by decide +kernel)
theorem C9 : cash [(18,18,20),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,9,18,36}) (by decide +kernel) C4 F7
theorem T7_102 : sieve roster 1 [(18,18,20),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,3,6,9,18,36} 18 18 21 ≤ 8 := (cost_forced {0,1,2,3,6,9,18,36} 18 18 21).trans (by decide +kernel)
theorem C10 : cash [(18,18,21),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,9,18,36}) (by decide +kernel) C4 F8
theorem T7_103 : sieve roster 1 [(18,18,21),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem T7_87 : sieve roster 1 [(18,18,36),(9,6,15),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,18,36}) (ds:=[0,1,2,3,6,9,15,18,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_89 : sieve roster 1 [(18,18,36),(9,9,15),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,18,36}) (ds:=[0,1,2,3,6,9,15,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_91 : sieve roster 1 [(24,18,42),(18,6,24),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,24,42}) (ds:=[0,1,2,3,6,9,18,24,42]) (mx:=42) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_92 : sieve roster 1 [(24,24,48),(18,6,24),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,24,48}) (ds:=[0,1,2,3,6,9,18,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_93 : sieve roster 1 [(18,18,36),(18,9,27),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,27,36}) (ds:=[0,1,2,3,6,9,18,27,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_94 : sieve roster 1 [(27,9,36),(18,9,27),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,27,36}) (ds:=[0,1,2,3,6,9,18,27,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_95 : sieve roster 1 [(27,18,45),(18,9,27),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,27,45}) (ds:=[0,1,2,3,6,9,18,27,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_96 : sieve roster 1 [(27,27,54),(18,9,27),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,27,54}) (ds:=[0,1,2,3,6,9,18,27,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_97 : sieve roster 1 [(18,9,27),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,27,36}) (ds:=[0,1,2,3,6,9,18,27,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_104 : sieve roster 1 [(18,18,24),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,24,36}) (ds:=[0,1,2,3,6,9,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_105 : sieve roster 1 [(18,18,27),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,27,36}) (ds:=[0,1,2,3,6,9,18,27,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_106 : sieve roster 1 [(36,6,42),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,36,42}) (ds:=[0,1,2,3,6,9,18,36,42]) (mx:=42) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_107 : sieve roster 1 [(36,9,45),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,36,45}) (ds:=[0,1,2,3,6,9,18,36,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_108 : sieve roster 1 [(36,18,54),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,36,54}) (ds:=[0,1,2,3,6,9,18,36,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_109 : sieve roster 1 [(36,36,72),(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,36,72}) (ds:=[0,1,2,3,6,9,18,36,72]) (mx:=72) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_39 : sieve roster 2 [(9,6,15),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,18}) (ds:=[0,1,2,3,6,9,15,18]) (mx:=18) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_87
theorem T6_40 : sieve roster 2 [(9,9,15),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,15,18}) (ds:=[0,1,2,3,6,9,15,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,15,33),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_88
  · exact T7_89
theorem T6_42 : sieve roster 2 [(18,6,24),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,24}) (ds:=[0,1,2,3,6,9,18,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_91
  · exact T7_92
theorem T6_43 : sieve roster 2 [(18,9,27),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,27}) (ds:=[0,1,2,3,6,9,18,27]) (mx:=27) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(27,9,36),(27,18,45),(27,27,54)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_93
  · exact T7_94
  · exact T7_95
  · exact T7_96
theorem T6_44 : sieve roster 2 [(18,18,36),(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18,36}) (ds:=[0,1,2,3,6,9,18,36]) (mx:=36) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,9,27),(18,18,15),(18,18,16),(18,18,17),(18,18,19),(18,18,20),(18,18,21),(18,18,24),(18,18,27),(36,6,42),(36,9,45),(36,18,54),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_97
  · exact T7_98
  · exact T7_99
  · exact T7_100
  · exact T7_101
  · exact T7_102
  · exact T7_103
  · exact T7_104
  · exact T7_105
  · exact T7_106
  · exact T7_107
  · exact T7_108
  · exact T7_109
theorem T5_18 : sieve roster 3 [(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9,18}) (ds:=[0,1,2,3,6,9,18]) (mx:=18) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,6,15),(9,9,15),(18,3,21),(18,6,24),(18,9,27),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_39
  · exact T6_40
  · exact T6_41
  · exact T6_42
  · exact T6_43
  · exact T6_44
theorem row5_18 : sieve roster 3 [(9,9,18),(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := T5_18
end GP18
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP25
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 8 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,6,12} 12 3 15 ≤ 5 := (cost_cut {0,1,2,3,6,12} 12 3 15 6 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 13 := tab_cons (D:={0,1,2,3,6,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,3,6,12,15} 12 6 18 ≤ 7 := (cost_basic {0,1,2,3,6,12,15} 12 6 18).trans (by decide +kernel)
theorem C2 : cash [(12,6,18),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C1 F1
theorem T6_57 : sieve roster 2 [(12,6,18),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem C3 : cash [(3,3,6),(2,1,3),(1,1,2)] ≤ 2 := (tab_basic _).trans (by decide +kernel)
theorem F2 : fee56 {0,1,2,3,6} 6 6 12 ≤ 5 := (cost_cut {0,1,2,3,6} 6 6 12 9 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,3,6}) (by decide +kernel) C3 F2
theorem C5 : cash [(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,3,6,12}) (by decide +kernel) C4 F0
theorem F3 : fee56 {0,1,2,3,6,12,15} 12 12 24 ≤ 8 := (cost_basic {0,1,2,3,6,12,15} 12 12 24).trans (by decide +kernel)
theorem C6 : cash [(12,12,24),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C5 F3
theorem T6_58 : sieve roster 2 [(12,12,24),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem C7 : cash [(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,3,6,12,15} 15 3 18 ≤ 6 := (cost_cut {0,1,2,3,6,12,15} 15 3 18 6 (by decide +kernel)).trans (by decide +kernel)
theorem C8 : cash [(15,3,18),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C7 F4
theorem T6_59 : sieve roster 2 [(15,3,18),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,3,6,12,15} 15 6 21 ≤ 8 := (cost_basic {0,1,2,3,6,12,15} 15 6 21).trans (by decide +kernel)
theorem C9 : cash [(15,6,21),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C5 F5
theorem T6_60 : sieve roster 2 [(15,6,21),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,3,6,12,15} 15 12 27 ≤ 9 := (cost_basic {0,1,2,3,6,12,15} 15 12 27).trans (by decide +kernel)
theorem C10 : cash [(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C1 F6
theorem F7 : fee56 {0,1,2,3,6,12,15,27} 15 15 30 ≤ 10 := (cost_basic {0,1,2,3,6,12,15,27} 15 15 30).trans (by decide +kernel)
theorem C11 : cash [(15,15,30),(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,27}) (by decide +kernel) C10 F7
theorem T7_143 : sieve roster 1 [(15,15,30),(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,3,6,12,15,27} 27 12 39 ≤ 10 := (cost_basic {0,1,2,3,6,12,15,27} 27 12 39).trans (by decide +kernel)
theorem C12 : cash [(27,12,39),(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,27}) (by decide +kernel) C10 F8
theorem T7_144 : sieve roster 1 [(27,12,39),(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem C13 : cash [(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C5 F6
theorem F9 : fee56 {0,1,2,3,6,12,15,27} 27 15 42 ≤ 11 := (cost_basic {0,1,2,3,6,12,15,27} 27 15 42).trans (by decide +kernel)
theorem C14 : cash [(27,15,42),(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,27}) (by decide +kernel) C13 F9
theorem T7_145 : sieve roster 1 [(27,15,42),(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,3,6,12,15} 15 15 30 ≤ 10 := (cost_basic {0,1,2,3,6,12,15} 15 15 30).trans (by decide +kernel)
theorem C15 : cash [(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,3,6,12,15,30} 15 12 27 ≤ 9 := (cost_basic {0,1,2,3,6,12,15,30} 15 12 27).trans (by decide +kernel)
theorem C16 : cash [(15,12,27),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C15 F11
theorem T7_147 : sieve roster 1 [(15,12,27),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem C17 : cash [(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F12 : fee56 {0,1,2,3,6,12,15,30} 15 15 16 ≤ 6 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 16).trans (by decide +kernel)
theorem C18 : cash [(15,15,16),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C17 F12
theorem T7_148 : sieve roster 1 [(15,15,16),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,3,6,12,15,30} 15 15 17 ≤ 7 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 17).trans (by decide +kernel)
theorem C19 : cash [(15,15,17),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C17 F13
theorem T7_149 : sieve roster 1 [(15,15,17),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,3,6,12,15,30} 15 15 18 ≤ 8 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 18).trans (by decide +kernel)
theorem C20 : cash [(15,15,18),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C17 F14
theorem T7_150 : sieve roster 1 [(15,15,18),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,3,6,12,15,30} 15 15 19 ≤ 8 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 19).trans (by decide +kernel)
theorem C21 : cash [(15,15,19),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C17 F15
theorem T7_151 : sieve roster 1 [(15,15,19),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,3,6,12,15,30} 15 15 20 ≤ 8 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 20).trans (by decide +kernel)
theorem C22 : cash [(15,15,20),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C17 F16
theorem T7_152 : sieve roster 1 [(15,15,20),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,3,6,12,15,30} 15 15 21 ≤ 9 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 21).trans (by decide +kernel)
theorem C23 : cash [(15,15,21),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C15 F17
theorem T7_153 : sieve roster 1 [(15,15,21),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,3,6,12,15,30} 15 15 22 ≤ 9 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 22).trans (by decide +kernel)
theorem C24 : cash [(15,15,22),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C15 F18
theorem T7_154 : sieve roster 1 [(15,15,22),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,3,6,12,15,30} 15 15 23 ≤ 9 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 23).trans (by decide +kernel)
theorem C25 : cash [(15,15,23),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C15 F19
theorem T7_155 : sieve roster 1 [(15,15,23),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,3,6,12,15,30} 15 15 24 ≤ 9 := (cost_forced {0,1,2,3,6,12,15,30} 15 15 24).trans (by decide +kernel)
theorem C26 : cash [(15,15,24),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C15 F20
theorem T7_156 : sieve roster 1 [(15,15,24),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem C27 : cash [(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,15}) (by decide +kernel) C5 F10
theorem F21 : fee56 {0,1,2,3,6,12,15,30} 15 15 27 ≤ 10 := (cost_basic {0,1,2,3,6,12,15,30} 15 15 27).trans (by decide +kernel)
theorem C28 : cash [(15,15,27),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C27 F21
theorem T7_157 : sieve roster 1 [(15,15,27),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,3,6,12,15,30} 30 6 36 ≤ 9 := (cost_basic {0,1,2,3,6,12,15,30} 30 6 36).trans (by decide +kernel)
theorem C29 : cash [(30,6,36),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C15 F22
theorem T7_158 : sieve roster 1 [(30,6,36),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,3,6,12,15,30} 30 12 42 ≤ 10 := (cost_basic {0,1,2,3,6,12,15,30} 30 12 42).trans (by decide +kernel)
theorem C30 : cash [(30,12,42),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,30}) (by decide +kernel) C27 F23
theorem T7_159 : sieve roster 1 [(30,12,42),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem T7_146 : sieve roster 1 [(27,27,54),(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,27,54}) (ds:=[0,1,2,3,6,12,15,27,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_160 : sieve roster 1 [(30,15,45),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,30,45}) (ds:=[0,1,2,3,6,12,15,30,45]) (mx:=45) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_161 : sieve roster 1 [(30,30,60),(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,30,60}) (ds:=[0,1,2,3,6,12,15,30,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_61 : sieve roster 2 [(15,12,27),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,27}) (ds:=[0,1,2,3,6,12,15,27]) (mx:=27) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30),(27,12,39),(27,15,42),(27,27,54)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_143
  · exact T7_144
  · exact T7_145
  · exact T7_146
theorem T6_62 : sieve roster 2 [(15,15,30),(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,30}) (ds:=[0,1,2,3,6,12,15,30]) (mx:=30) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,12,27),(15,15,16),(15,15,17),(15,15,18),(15,15,19),(15,15,20),(15,15,21),(15,15,22),(15,15,23),(15,15,24),(15,15,27),(30,6,36),(30,12,42),(30,15,45),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_147
  · exact T7_148
  · exact T7_149
  · exact T7_150
  · exact T7_151
  · exact T7_152
  · exact T7_153
  · exact T7_154
  · exact T7_155
  · exact T7_156
  · exact T7_157
  · exact T7_158
  · exact T7_159
  · exact T7_160
  · exact T7_161
theorem T5_25 : sieve roster 3 [(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15}) (ds:=[0,1,2,3,6,12,15]) (mx:=15) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,6,18),(12,12,24),(15,3,18),(15,6,21),(15,12,27),(15,15,30)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_57
  · exact T6_58
  · exact T6_59
  · exact T6_60
  · exact T6_61
  · exact T6_62
theorem row5_25 : sieve roster 3 [(12,3,15),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := T5_25
end GP25
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP39
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 14 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,5,9,18} 9 9 13 ≤ 6 := (cost_packed {0,1,2,4,5,9,18} 9 9 13 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(9,9,13),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,5,9,18}) (by decide +kernel) C0 F0
theorem T6_116 : sieve roster 2 [(9,9,13),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem F1 : fee56 {0,1,2,4,5,9,18} 9 9 14 ≤ 7 := (cost_packed {0,1,2,4,5,9,18} 9 9 14 10 (by decide +kernel)).trans (by decide +kernel)
theorem C2 : cash [(9,9,14),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,5,9,18}) (by decide +kernel) C0 F1
theorem F2 : fee56 {0,1,2,4,5,9,14,18} 18 14 32 ≤ 11 := (cost_basic {0,1,2,4,5,9,14,18} 18 14 32).trans (by decide +kernel)
theorem C3 : cash [(18,14,32),(9,9,14),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,9,14,18}) (by decide +kernel) C2 F2
theorem T7_387 : sieve roster 1 [(18,14,32),(9,9,14),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,5,9,18,36} 18 18 15 ≤ 5 := (cost_forced {0,1,2,4,5,9,18,36} 18 18 15).trans (by decide +kernel)
theorem C5 : cash [(18,18,15),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,9,18,36}) (by decide +kernel) C4 F3
theorem T7_397 : sieve roster 1 [(18,18,15),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,5,9,18,36} 18 18 16 ≤ 5 := (cost_forced {0,1,2,4,5,9,18,36} 18 18 16).trans (by decide +kernel)
theorem C6 : cash [(18,18,16),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,9,18,36}) (by decide +kernel) C4 F4
theorem T7_398 : sieve roster 1 [(18,18,16),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,5,9,18,36} 18 18 17 ≤ 5 := (cost_forced {0,1,2,4,5,9,18,36} 18 18 17).trans (by decide +kernel)
theorem C7 : cash [(18,18,17),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,5,9,18,36}) (by decide +kernel) C4 F5
theorem T7_399 : sieve roster 1 [(18,18,17),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,5,9,18,36} 18 18 19 ≤ 6 := (cost_forced {0,1,2,4,5,9,18,36} 18 18 19).trans (by decide +kernel)
theorem C8 : cash [(18,18,19),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,5,9,18,36}) (by decide +kernel) C4 F6
theorem T7_400 : sieve roster 1 [(18,18,19),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,5,9,18,36} 18 18 20 ≤ 7 := (cost_forced {0,1,2,4,5,9,18,36} 18 18 20).trans (by decide +kernel)
theorem C9 : cash [(18,18,20),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,5,9,18,36}) (by decide +kernel) C4 F7
theorem T7_401 : sieve roster 1 [(18,18,20),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,5,9,18,36} 18 18 22 ≤ 8 := (cost_forced {0,1,2,4,5,9,18,36} 18 18 22).trans (by decide +kernel)
theorem C10 : cash [(18,18,22),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,5,9,18,36}) (by decide +kernel) C4 F8
theorem T7_402 : sieve roster 1 [(18,18,22),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem T7_385 : sieve roster 1 [(18,18,36),(9,5,14),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,18,36}) (ds:=[0,1,2,4,5,9,14,18,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_388 : sieve roster 1 [(18,18,36),(9,9,14),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,18,36}) (ds:=[0,1,2,4,5,9,14,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_389 : sieve roster 1 [(22,22,44),(18,4,22),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,22,44}) (ds:=[0,1,2,4,5,9,18,22,44]) (mx:=44) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_390 : sieve roster 1 [(23,18,41),(18,5,23),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,23,41}) (ds:=[0,1,2,4,5,9,18,23,41]) (mx:=41) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_391 : sieve roster 1 [(23,23,46),(18,5,23),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,23,46}) (ds:=[0,1,2,4,5,9,18,23,46]) (mx:=46) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_392 : sieve roster 1 [(18,18,36),(18,9,27),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,27,36}) (ds:=[0,1,2,4,5,9,18,27,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_393 : sieve roster 1 [(27,9,36),(18,9,27),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,27,36}) (ds:=[0,1,2,4,5,9,18,27,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_394 : sieve roster 1 [(27,18,45),(18,9,27),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,27,45}) (ds:=[0,1,2,4,5,9,18,27,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_395 : sieve roster 1 [(27,27,54),(18,9,27),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,27,54}) (ds:=[0,1,2,4,5,9,18,27,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_396 : sieve roster 1 [(18,9,27),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,27,36}) (ds:=[0,1,2,4,5,9,18,27,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_403 : sieve roster 1 [(18,18,23),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,23,36}) (ds:=[0,1,2,4,5,9,18,23,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_404 : sieve roster 1 [(18,18,27),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,27,36}) (ds:=[0,1,2,4,5,9,18,27,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_405 : sieve roster 1 [(36,5,41),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,36,41}) (ds:=[0,1,2,4,5,9,18,36,41]) (mx:=41) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_406 : sieve roster 1 [(36,9,45),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,36,45}) (ds:=[0,1,2,4,5,9,18,36,45]) (mx:=45) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_407 : sieve roster 1 [(36,18,54),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,36,54}) (ds:=[0,1,2,4,5,9,18,36,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_408 : sieve roster 1 [(36,36,72),(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,36,72}) (ds:=[0,1,2,4,5,9,18,36,72]) (mx:=72) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_115 : sieve roster 2 [(9,5,14),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,18}) (ds:=[0,1,2,4,5,9,14,18]) (mx:=18) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_385
theorem T6_117 : sieve roster 2 [(9,9,14),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,14,18}) (ds:=[0,1,2,4,5,9,14,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,14,32),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_387
  · exact T7_388
theorem T6_118 : sieve roster 2 [(18,4,22),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,22}) (ds:=[0,1,2,4,5,9,18,22]) (mx:=22) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_389
theorem T6_119 : sieve roster 2 [(18,5,23),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,23}) (ds:=[0,1,2,4,5,9,18,23]) (mx:=23) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(23,18,41),(23,23,46)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_390
  · exact T7_391
theorem T6_120 : sieve roster 2 [(18,9,27),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,27}) (ds:=[0,1,2,4,5,9,18,27]) (mx:=27) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(27,9,36),(27,18,45),(27,27,54)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_392
  · exact T7_393
  · exact T7_394
  · exact T7_395
theorem T6_121 : sieve roster 2 [(18,18,36),(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18,36}) (ds:=[0,1,2,4,5,9,18,36]) (mx:=36) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,9,27),(18,18,15),(18,18,16),(18,18,17),(18,18,19),(18,18,20),(18,18,22),(18,18,23),(18,18,27),(36,5,41),(36,9,45),(36,18,54),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_396
  · exact T7_397
  · exact T7_398
  · exact T7_399
  · exact T7_400
  · exact T7_401
  · exact T7_402
  · exact T7_403
  · exact T7_404
  · exact T7_405
  · exact T7_406
  · exact T7_407
  · exact T7_408
theorem T5_39 : sieve roster 3 [(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9,18}) (ds:=[0,1,2,4,5,9,18]) (mx:=18) (k:=14) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,5,14),(9,9,13),(9,9,14),(18,4,22),(18,5,23),(18,9,27),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_115
  · exact T6_116
  · exact T6_117
  · exact T6_118
  · exact T6_119
  · exact T6_120
  · exact T6_121
theorem row5_39 : sieve roster 3 [(9,9,18),(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := T5_39
end GP39
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP49
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6} 4 4 8 ≤ 2 := (cost_cut {0,1,2,4,6} 4 4 8 6 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 5 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,8} 8 6 14 ≤ 7 := (cost_basic {0,1,2,4,6,8} 8 6 14).trans (by decide +kernel)
theorem C2 : cash [(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 12 := tab_cons (D:={0,1,2,4,6,8}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,6,8,14} 8 8 16 ≤ 8 := (cost_basic {0,1,2,4,6,8,14} 8 8 16).trans (by decide +kernel)
theorem C3 : cash [(8,8,16),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,14}) (by decide +kernel) C2 F2
theorem T6_152 : sieve roster 2 [(8,8,16),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,6,8,14} 14 6 20 ≤ 8 := (cost_basic {0,1,2,4,6,8,14} 14 6 20).trans (by decide +kernel)
theorem C4 : cash [(14,6,20),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,14}) (by decide +kernel) C2 F3
theorem T6_153 : sieve roster 2 [(14,6,20),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,8,14} 14 8 22 ≤ 9 := (cost_basic {0,1,2,4,6,8,14} 14 8 22).trans (by decide +kernel)
theorem C5 : cash [(14,8,22),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,8,14}) (by decide +kernel) C2 F4
theorem F5 : fee56 {0,1,2,4,6,8,14,22} 22 14 36 ≤ 11 := (cost_basic {0,1,2,4,6,8,14,22} 22 14 36).trans (by decide +kernel)
theorem C6 : cash [(22,14,36),(14,8,22),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,22}) (by decide +kernel) C5 F5
theorem T7_519 : sieve roster 1 [(22,14,36),(14,8,22),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem C7 : cash [(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F6 : fee56 {0,1,2,4,6,8,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 18).trans (by decide +kernel)
theorem C8 : cash [(14,14,18),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C7 F6
theorem T7_521 : sieve roster 1 [(14,14,18),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,8,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 20).trans (by decide +kernel)
theorem C9 : cash [(14,14,20),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C7 F7
theorem T7_522 : sieve roster 1 [(14,14,20),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,6,8,14} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,8,14} 14 14 28).trans (by decide +kernel)
theorem C10 : cash [(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,8,14}) (by decide +kernel) C2 F8
theorem F9 : fee56 {0,1,2,4,6,8,14,28} 14 14 22 ≤ 10 := (cost_basic {0,1,2,4,6,8,14,28} 14 14 22).trans (by decide +kernel)
theorem C11 : cash [(14,14,22),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C10 F9
theorem T7_523 : sieve roster 1 [(14,14,22),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,6,8,14,28} 28 8 36 ≤ 10 := (cost_basic {0,1,2,4,6,8,14,28} 28 8 36).trans (by decide +kernel)
theorem C12 : cash [(28,8,36),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C10 F10
theorem T7_524 : sieve roster 1 [(28,8,36),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem L8_75 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_76 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_77 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_78 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_79 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_80 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_81 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_82 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_83 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_84 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_85 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_86 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_87 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_88 : sieve roster 0 [(28,28,36),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_89 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_520 : sieve roster 1 [(22,22,44),(14,8,22),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,44}) (ds:=[0,1,2,4,6,8,14,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_525 : sieve roster 1 [(28,14,42),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,42}) (ds:=[0,1,2,4,6,8,14,28,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_526 : sieve roster 1 [(28,28,56),(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,56}) (ds:=[0,1,2,4,6,8,14,28,56]) (mx:=56) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,36),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_75
  · exact L8_76
  · exact L8_77
  · exact L8_78
  · exact L8_79
  · exact L8_80
  · exact L8_81
  · exact L8_82
  · exact L8_83
  · exact L8_84
  · exact L8_85
  · exact L8_86
  · exact L8_87
  · exact L8_88
  · exact L8_89
theorem T6_154 : sieve roster 2 [(14,8,22),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22}) (ds:=[0,1,2,4,6,8,14,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,14,36),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_519
  · exact T7_520
theorem T6_155 : sieve roster 2 [(14,14,28),(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28}) (ds:=[0,1,2,4,6,8,14,28]) (mx:=28) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,18),(14,14,20),(14,14,22),(28,8,36),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_521
  · exact T7_522
  · exact T7_523
  · exact T7_524
  · exact T7_525
  · exact T7_526
theorem T5_49 : sieve roster 3 [(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14}) (ds:=[0,1,2,4,6,8,14]) (mx:=14) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16),(14,6,20),(14,8,22),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_152
  · exact T6_153
  · exact T6_154
  · exact T6_155
theorem row5_49 : sieve roster 3 [(8,6,14),(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := T5_49
end GP49
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP56
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 13 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,8,14} 8 8 16 ≤ 7 := (cost_packed {0,1,2,4,6,8,14} 8 8 16 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,16),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,14}) (by decide +kernel) C0 F0
theorem T6_172 : sieve roster 2 [(8,8,16),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,6,8,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 18).trans (by decide +kernel)
theorem C3 : cash [(14,14,18),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C2 F1
theorem T7_571 : sieve roster 1 [(14,14,18),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,6,8,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 20).trans (by decide +kernel)
theorem C4 : cash [(14,14,20),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C2 F2
theorem T7_572 : sieve roster 1 [(14,14,20),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem L8_111 : sieve roster 0 [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_112 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_113 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_114 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_115 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_116 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_117 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_118 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_119 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_120 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_121 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_122 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_123 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_124 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_125 : sieve roster 0 [(28,28,36),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_126 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_568 : sieve roster 1 [(20,20,40),(14,6,20),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,20,40}) (ds:=[0,1,2,4,6,8,14,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_569 : sieve roster 1 [(22,14,36),(14,8,22),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,36}) (ds:=[0,1,2,4,6,8,14,22,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_570 : sieve roster 1 [(22,22,44),(14,8,22),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,44}) (ds:=[0,1,2,4,6,8,14,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_573 : sieve roster 1 [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,28}) (ds:=[0,1,2,4,6,8,14,22,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_111
theorem T7_574 : sieve roster 1 [(28,8,36),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,36}) (ds:=[0,1,2,4,6,8,14,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_575 : sieve roster 1 [(28,14,42),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,42}) (ds:=[0,1,2,4,6,8,14,28,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_576 : sieve roster 1 [(28,28,56),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,56}) (ds:=[0,1,2,4,6,8,14,28,56]) (mx:=56) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,36),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_112
  · exact L8_113
  · exact L8_114
  · exact L8_115
  · exact L8_116
  · exact L8_117
  · exact L8_118
  · exact L8_119
  · exact L8_120
  · exact L8_121
  · exact L8_122
  · exact L8_123
  · exact L8_124
  · exact L8_125
  · exact L8_126
theorem T6_173 : sieve roster 2 [(14,6,20),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,20}) (ds:=[0,1,2,4,6,8,14,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_568
theorem T6_174 : sieve roster 2 [(14,8,22),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22}) (ds:=[0,1,2,4,6,8,14,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,14,36),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_569
  · exact T7_570
theorem T6_175 : sieve roster 2 [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28}) (ds:=[0,1,2,4,6,8,14,28]) (mx:=28) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,18),(14,14,20),(14,14,22),(28,8,36),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_571
  · exact T7_572
  · exact T7_573
  · exact T7_574
  · exact T7_575
  · exact T7_576
theorem T5_56 : sieve roster 3 [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14}) (ds:=[0,1,2,4,6,8,14]) (mx:=14) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16),(14,6,20),(14,8,22),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_172
  · exact T6_173
  · exact T6_174
  · exact T6_175
theorem row5_56 : sieve roster 3 [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := T5_56
end GP56
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP87
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,8,14} 8 8 16 ≤ 7 := (cost_packed {0,1,2,4,6,8,14} 8 8 16 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,16),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,14}) (by decide +kernel) C0 F0
theorem T6_327 : sieve roster 2 [(8,8,16),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,6,8,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 18).trans (by decide +kernel)
theorem C3 : cash [(14,14,18),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C2 F1
theorem T7_1212 : sieve roster 1 [(14,14,18),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,6,8,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 20).trans (by decide +kernel)
theorem C4 : cash [(14,14,20),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C2 F2
theorem T7_1213 : sieve roster 1 [(14,14,20),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem L8_286 : sieve roster 0 [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_287 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_288 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_289 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_290 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_291 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_292 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_293 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_294 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_295 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_296 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_297 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_298 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_299 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_300 : sieve roster 0 [(28,28,36),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_301 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1209 : sieve roster 1 [(20,20,40),(14,6,20),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,20,40}) (ds:=[0,1,2,4,6,8,14,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1210 : sieve roster 1 [(22,14,36),(14,8,22),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,36}) (ds:=[0,1,2,4,6,8,14,22,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1211 : sieve roster 1 [(22,22,44),(14,8,22),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,44}) (ds:=[0,1,2,4,6,8,14,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1214 : sieve roster 1 [(14,14,22),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,28}) (ds:=[0,1,2,4,6,8,14,22,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_286
theorem T7_1215 : sieve roster 1 [(28,8,36),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,36}) (ds:=[0,1,2,4,6,8,14,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1216 : sieve roster 1 [(28,14,42),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,42}) (ds:=[0,1,2,4,6,8,14,28,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1217 : sieve roster 1 [(28,28,56),(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,56}) (ds:=[0,1,2,4,6,8,14,28,56]) (mx:=56) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,36),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_287
  · exact L8_288
  · exact L8_289
  · exact L8_290
  · exact L8_291
  · exact L8_292
  · exact L8_293
  · exact L8_294
  · exact L8_295
  · exact L8_296
  · exact L8_297
  · exact L8_298
  · exact L8_299
  · exact L8_300
  · exact L8_301
theorem T6_328 : sieve roster 2 [(14,6,20),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,20}) (ds:=[0,1,2,4,6,8,14,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1209
theorem T6_329 : sieve roster 2 [(14,8,22),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22}) (ds:=[0,1,2,4,6,8,14,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,14,36),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1210
  · exact T7_1211
theorem T6_330 : sieve roster 2 [(14,14,28),(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28}) (ds:=[0,1,2,4,6,8,14,28]) (mx:=28) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,18),(14,14,20),(14,14,22),(28,8,36),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1212
  · exact T7_1213
  · exact T7_1214
  · exact T7_1215
  · exact T7_1216
  · exact T7_1217
theorem T5_87 : sieve roster 3 [(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14}) (ds:=[0,1,2,4,6,8,14]) (mx:=14) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16),(14,6,20),(14,8,22),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_327
  · exact T6_328
  · exact T6_329
  · exact T6_330
theorem row5_87 : sieve roster 3 [(8,6,14),(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := T5_87
end GP87
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP95
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 13 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,8,14} 8 8 16 ≤ 7 := (cost_packed {0,1,2,4,6,8,14} 8 8 16 10 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,16),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,8,14}) (by decide +kernel) C0 F0
theorem T6_349 : sieve roster 2 [(8,8,16),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,6,8,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 18).trans (by decide +kernel)
theorem C3 : cash [(14,14,18),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C2 F1
theorem T7_1267 : sieve roster 1 [(14,14,18),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,6,8,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,8,14,28} 14 14 20).trans (by decide +kernel)
theorem C4 : cash [(14,14,20),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,8,14,28}) (by decide +kernel) C2 F2
theorem T7_1268 : sieve roster 1 [(14,14,20),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem L8_305 : sieve roster 0 [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_306 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_307 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_308 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_309 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_310 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_311 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_312 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_313 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_314 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_315 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_316 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_317 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_318 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_319 : sieve roster 0 [(28,28,36),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_320 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1264 : sieve roster 1 [(20,20,40),(14,6,20),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,20,40}) (ds:=[0,1,2,4,6,8,14,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1265 : sieve roster 1 [(22,14,36),(14,8,22),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,36}) (ds:=[0,1,2,4,6,8,14,22,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1266 : sieve roster 1 [(22,22,44),(14,8,22),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,44}) (ds:=[0,1,2,4,6,8,14,22,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1269 : sieve roster 1 [(14,14,22),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22,28}) (ds:=[0,1,2,4,6,8,14,22,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_305
theorem T7_1270 : sieve roster 1 [(28,8,36),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,36}) (ds:=[0,1,2,4,6,8,14,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1271 : sieve roster 1 [(28,14,42),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,42}) (ds:=[0,1,2,4,6,8,14,28,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1272 : sieve roster 1 [(28,28,56),(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28,56}) (ds:=[0,1,2,4,6,8,14,28,56]) (mx:=56) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,36),(28,28,42)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_306
  · exact L8_307
  · exact L8_308
  · exact L8_309
  · exact L8_310
  · exact L8_311
  · exact L8_312
  · exact L8_313
  · exact L8_314
  · exact L8_315
  · exact L8_316
  · exact L8_317
  · exact L8_318
  · exact L8_319
  · exact L8_320
theorem T6_350 : sieve roster 2 [(14,6,20),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,20}) (ds:=[0,1,2,4,6,8,14,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1264
theorem T6_351 : sieve roster 2 [(14,8,22),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,22}) (ds:=[0,1,2,4,6,8,14,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,14,36),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1265
  · exact T7_1266
theorem T6_352 : sieve roster 2 [(14,14,28),(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14,28}) (ds:=[0,1,2,4,6,8,14,28]) (mx:=28) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,18),(14,14,20),(14,14,22),(28,8,36),(28,14,42),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1267
  · exact T7_1268
  · exact T7_1269
  · exact T7_1270
  · exact T7_1271
  · exact T7_1272
theorem T5_95 : sieve roster 3 [(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,14}) (ds:=[0,1,2,4,6,8,14]) (mx:=14) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16),(14,6,20),(14,8,22),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T6_349
  · exact T6_350
  · exact T6_351
  · exact T6_352
theorem row5_95 : sieve roster 3 [(8,6,14),(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := T5_95
end GP95
end MF25.ChapterSix.Table56
end
