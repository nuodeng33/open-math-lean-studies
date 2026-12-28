module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- GuidedBundle018_0.lean
section
namespace MF25.ChapterSix.Table56
namespace GP108
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10} 8 2 9 ≤ 3 := (cost_cut {0,1,2,4,8,10} 8 2 9 4 (by decide +kernel)).trans (by decide +kernel)
theorem C2 : cash [(8,2,9),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F1
theorem T5_108 : sieve roster 3 [(8,2,9),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem row5_108 : sieve roster 3 [(8,2,9),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_108
end GP108
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP111
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10} 10 1 11 ≤ 3 := (cost_cut {0,1,2,4,8,10} 10 1 11 2 (by decide +kernel)).trans (by decide +kernel)
theorem C2 : cash [(10,1,11),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F1
theorem T5_111 : sieve roster 3 [(10,1,11),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem row5_111 : sieve roster 3 [(10,1,11),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_111
end GP111
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP118
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(4,4,7),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 4 4 7 [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T5_118 : sieve roster 3 [(4,4,7),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 3 B0
theorem row5_118 : sieve roster 3 [(4,4,7),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_118
end GP118
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP119
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 9 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,12} 8 1 9 ≤ 2 := (cost_cut {0,1,2,4,8,12} 8 1 9 2 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 11 := tab_cons (D:={0,1,2,4,8,12}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,9,12} 12 9 21 ≤ 9 := (cost_basic {0,1,2,4,8,9,12} 12 9 21).trans (by decide +kernel)
theorem C2 : cash [(12,9,21),(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,9,12}) (by decide +kernel) C1 F1
theorem T6_459 : sieve roster 2 [(12,9,21),(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,9,12} 12 12 24 ≤ 10 := (cost_basic {0,1,2,4,8,9,12} 12 12 24).trans (by decide +kernel)
theorem C3 : cash [(12,12,24),(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,9,12}) (by decide +kernel) C1 F2
theorem F3 : fee56 {0,1,2,4,8,9,12,24} 24 12 36 ≤ 11 := (cost_basic {0,1,2,4,8,9,12,24} 24 12 36).trans (by decide +kernel)
theorem C4 : cash [(24,12,36),(12,12,24),(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,9,12,24}) (by decide +kernel) C3 F3
theorem T7_1635 : sieve roster 1 [(24,12,36),(12,12,24),(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem T7_1636 : sieve roster 1 [(24,24,48),(12,12,24),(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24,48}) (ds:=[0,1,2,4,8,9,12,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_460 : sieve roster 2 [(12,12,24),(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12,24}) (ds:=[0,1,2,4,8,9,12,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1635
  · exact T7_1636
theorem T5_119 : sieve roster 3 [(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9,12}) (ds:=[0,1,2,4,8,9,12]) (mx:=12) (k:=12) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,9,21),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T6_459
  · exact T6_460
theorem row5_119 : sieve roster 3 [(8,1,9),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_119
end GP119
end MF25.ChapterSix.Table56
end
