module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow019.lean
section
namespace MF25.ChapterSix.Table56
namespace GP122
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(8,4,7),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 8 4 7 [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T5_122 : sieve roster 3 [(8,4,7),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 3 B0
theorem row5_122 : sieve roster 3 [(8,4,7),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_122
end GP122
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP133
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2131 : sieve roster 1 [(24,24,48),(16,8,24),(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,48}) (ds:=[0,1,2,4,6,8,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2132 : sieve roster 1 [(32,16,48),(16,16,32),(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,48}) (ds:=[0,1,2,4,6,8,16,32,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2133 : sieve roster 1 [(32,32,64),(16,16,32),(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,64}) (ds:=[0,1,2,4,6,8,16,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_569 : sieve roster 2 [(16,8,24),(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24}) (ds:=[0,1,2,4,6,8,16,24]) (mx:=24) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2131
theorem T6_570 : sieve roster 2 [(16,16,32),(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32}) (ds:=[0,1,2,4,6,8,16,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2132
  · exact T7_2133
theorem T5_133 : sieve roster 3 [(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16}) (ds:=[0,1,2,4,6,8,16]) (mx:=16) (k:=12) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T6_569
  · exact T6_570
theorem row5_133 : sieve roster 3 [(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_133
end GP133
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP135
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2135 : sieve roster 1 [(24,24,48),(16,8,24),(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,48}) (ds:=[0,1,2,4,6,8,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2136 : sieve roster 1 [(32,16,48),(16,16,32),(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,48}) (ds:=[0,1,2,4,6,8,16,32,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2137 : sieve roster 1 [(32,32,64),(16,16,32),(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,64}) (ds:=[0,1,2,4,6,8,16,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_572 : sieve roster 2 [(16,8,24),(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24}) (ds:=[0,1,2,4,6,8,16,24]) (mx:=24) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2135
theorem T6_573 : sieve roster 2 [(16,16,32),(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32}) (ds:=[0,1,2,4,6,8,16,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2136
  · exact T7_2137
theorem T5_135 : sieve roster 3 [(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16}) (ds:=[0,1,2,4,6,8,16]) (mx:=16) (k:=12) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T6_572
  · exact T6_573
theorem row5_135 : sieve roster 3 [(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_135
end GP135
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP141
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_2243 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24,48}) (ds:=[0,1,2,4,6,8,16,24,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2244 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,48}) (ds:=[0,1,2,4,6,8,16,32,48]) (mx:=48) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2245 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32,64}) (ds:=[0,1,2,4,6,8,16,32,64]) (mx:=64) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_605 : sieve roster 2 [(16,8,24),(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,24}) (ds:=[0,1,2,4,6,8,16,24]) (mx:=24) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_2243
theorem T6_606 : sieve roster 2 [(16,16,32),(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16,32}) (ds:=[0,1,2,4,6,8,16,32]) (mx:=32) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2244
  · exact T7_2245
theorem T5_141 : sieve roster 3 [(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8,16}) (ds:=[0,1,2,4,6,8,16]) (mx:=16) (k:=12) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T6_605
  · exact T6_606
theorem row5_141 : sieve roster 3 [(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_141
end GP141
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_122 : sieve roster 3 [(8,4,7),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP122.row5_122
theorem row5_133 : sieve roster 3 [(4,2,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP133.row5_133
theorem row5_135 : sieve roster 3 [(4,4,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP135.row5_135
theorem row5_141 : sieve roster 3 [(8,8,6),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP141.row5_141
#print axioms row5_141
end MF25.ChapterSix.Table56
end
