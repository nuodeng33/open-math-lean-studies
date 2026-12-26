import LeanSlice036_6
import QuickCut
import Deficit
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_1060 : sieve roster 1 [(28,12,40),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,40}) (ds:=[0,1,2,4,6,12,24,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1061 : sieve roster 1 [(28,24,52),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,52}) (ds:=[0,1,2,4,6,12,24,28,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_245
theorem T7_1062 : sieve roster 1 [(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,56}) (ds:=[0,1,2,4,6,12,24,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,24,52),(28,28,17),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,37),(28,28,38),(28,28,39),(28,28,40),(28,28,41),(28,28,42),(28,28,43),(28,28,44),(28,28,45),(28,28,46),(28,28,47),(28,28,48),(28,28,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_246
  · exact L8_247
  · exact L8_248
  · exact L8_249
  · exact L8_250
  · exact L8_251
  · exact L8_252
  · exact L8_253
  · exact L8_254
  · exact L8_255
  · exact L8_256
  · exact L8_257
  · exact L8_258
  · exact L8_259
  · exact L8_260
  · exact L8_261
  · exact L8_262
  · exact L8_263
  · exact L8_264
  · exact L8_265
  · exact L8_266
  · exact L8_267
  · exact L8_268
  · exact L8_269
  · exact L8_270
  · exact L8_271
  · exact L8_272
  · exact L8_273
  · exact L8_274
  · exact L8_275
  · exact L8_276
  · exact L8_277
theorem T7_1088 : sieve roster 1 [(24,12,36),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1089 : sieve roster 1 [(24,24,48),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,48}) (ds:=[0,1,2,4,6,12,24,30,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1091 : sieve roster 1 [(30,6,36),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1092 : sieve roster 1 [(30,12,42),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,42}) (ds:=[0,1,2,4,6,12,24,30,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1093 : sieve roster 1 [(30,24,54),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,54}) (ds:=[0,1,2,4,6,12,24,30,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1094 : sieve roster 1 [(30,30,60),(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,60}) (ds:=[0,1,2,4,6,12,24,30,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1101 : sieve roster 1 [(12,12,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1108 : sieve roster 1 [(24,6,30),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1123 : sieve roster 1 [(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,36}) (ds:=[0,1,2,4,6,12,24,28,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_279
theorem T7_1125 : sieve roster 1 [(24,12,30),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,36}) (ds:=[0,1,2,4,6,12,24,30,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1131 : sieve roster 1 [(24,24,48),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1133 : sieve roster 1 [(36,4,40),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,40}) (ds:=[0,1,2,4,6,12,24,36,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1134 : sieve roster 1 [(36,6,42),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,42}) (ds:=[0,1,2,4,6,12,24,36,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1135 : sieve roster 1 [(36,12,48),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1136 : sieve roster 1 [(36,24,60),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,60}) (ds:=[0,1,2,4,6,12,24,36,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_280
theorem T7_1137 : sieve roster 1 [(36,36,72),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,72}) (ds:=[0,1,2,4,6,12,24,36,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1140 : sieve roster 1 [(12,6,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1145 : sieve roster 1 [(12,12,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,48}) (ds:=[0,1,2,4,6,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1147 : sieve roster 1 [(12,12,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1154 : sieve roster 1 [(24,4,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,48}) (ds:=[0,1,2,4,6,12,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1155 : sieve roster 1 [(24,6,30),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,48}) (ds:=[0,1,2,4,6,12,24,30,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1156 : sieve roster 1 [(24,12,36),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1170 : sieve roster 1 [(24,24,26),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,26,48}) (ds:=[0,1,2,4,6,12,24,26,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1171 : sieve roster 1 [(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,48}) (ds:=[0,1,2,4,6,12,24,28,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_281
theorem T7_1172 : sieve roster 1 [(24,24,30),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30,48}) (ds:=[0,1,2,4,6,12,24,30,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1173 : sieve roster 1 [(24,24,36),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36,48}) (ds:=[0,1,2,4,6,12,24,36,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1176 : sieve roster 1 [(48,4,52),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,52}) (ds:=[0,1,2,4,6,12,24,48,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1177 : sieve roster 1 [(48,6,54),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,54}) (ds:=[0,1,2,4,6,12,24,48,54]) (mx:=54) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1178 : sieve roster 1 [(48,12,60),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,60}) (ds:=[0,1,2,4,6,12,24,48,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_282
theorem T7_1179 : sieve roster 1 [(48,24,72),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,72}) (ds:=[0,1,2,4,6,12,24,48,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_283
theorem T7_1180 : sieve roster 1 [(48,48,96),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48,96}) (ds:=[0,1,2,4,6,12,24,48,96]) (mx:=96) (k:=39) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_294 : sieve roster 2 [(6,6,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24}) (ds:=[0,1,2,4,6,10,12,24]) (mx:=24) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1003
  · exact T7_1004
theorem T6_298 : sieve roster 2 [(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24}) (ds:=[0,1,2,4,6,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1011
  · exact T7_1012
  · exact T7_1013
  · exact T7_1014
theorem T6_299 : sieve roster 2 [(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24}) (ds:=[0,1,2,4,6,12,18,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,30),(18,18,36),(24,6,30),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1015
  · exact T7_1016
  · exact T7_1017
  · exact T7_1018
  · exact T7_1019
  · exact T7_1020
theorem T6_303 : sieve roster 2 [(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,13,24}) (ds:=[0,1,2,4,6,12,13,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,6,30),(24,12,36),(24,13,37),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1027
  · exact T7_1028
  · exact T7_1029
  · exact T7_1030
theorem T6_304 : sieve roster 2 [(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,24}) (ds:=[0,1,2,4,6,12,14,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(24,4,28),(24,6,30),(24,12,36),(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1031
  · exact T7_1032
  · exact T7_1033
  · exact T7_1034
  · exact T7_1035
  · exact T7_1036
theorem T6_305 : sieve roster 2 [(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24}) (ds:=[0,1,2,4,6,12,16,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,4,28),(24,6,30),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1037
  · exact T7_1038
  · exact T7_1039
  · exact T7_1040
  · exact T7_1041
  · exact T7_1042
  · exact T7_1043
theorem T6_306 : sieve roster 2 [(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24}) (ds:=[0,1,2,4,6,12,18,24]) (mx:=24) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,30),(18,18,36),(24,4,28),(24,6,30),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1044
  · exact T7_1045
  · exact T7_1046
  · exact T7_1047
  · exact T7_1048
  · exact T7_1049
  · exact T7_1050
theorem T6_308 : sieve roster 2 [(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,26}) (ds:=[0,1,2,4,6,12,24,26]) (mx:=26) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48),(26,12,38),(26,24,50),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1053
  · exact T7_1054
  · exact T7_1055
  · exact T7_1056
theorem T6_309 : sieve roster 2 [(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28}) (ds:=[0,1,2,4,6,12,24,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48),(28,6,34),(28,12,40),(28,24,52),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1057
  · exact T7_1058
  · exact T7_1059
  · exact T7_1060
  · exact T7_1061
  · exact T7_1062
theorem T6_310 : sieve roster 2 [(24,6,30),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,30}) (ds:=[0,1,2,4,6,12,24,30]) (mx:=30) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,6,14),(24,6,15),(24,6,16),(24,6,17),(24,6,18),(24,6,19),(24,6,20),(24,6,21),(24,6,22),(24,6,23),(24,6,25),(24,6,26),(24,6,27),(24,6,28),(24,6,29),(24,12,36),(24,24,48),(30,4,34),(30,6,36),(30,12,42),(30,24,54),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1063
  · exact T7_1064
  · exact T7_1065
  · exact T7_1066
  · exact T7_1067
  · exact T7_1068
  · exact T7_1069
  · exact T7_1070
  · exact T7_1071
  · exact T7_1072
  · exact T7_1073
  · exact T7_1074
  · exact T7_1075
  · exact T7_1076
  · exact T7_1077
  · exact T7_1078
  · exact T7_1079
  · exact T7_1080
  · exact T7_1081
  · exact T7_1082
  · exact T7_1083
  · exact T7_1084
  · exact T7_1085
  · exact T7_1086
  · exact T7_1087
  · exact T7_1088
  · exact T7_1089
  · exact T7_1090
  · exact T7_1091
  · exact T7_1092
  · exact T7_1093
  · exact T7_1094
end GP79
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T6_311 : sieve roster 2 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,36}) (ds:=[0,1,2,4,6,12,24,36]) (mx:=36) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,6,18),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,4,28),(24,6,30),(24,12,13),(24,12,14),(24,12,15),(24,12,16),(24,12,17),(24,12,18),(24,12,19),(24,12,20),(24,12,21),(24,12,22),(24,12,23),(24,12,25),(24,12,26),(24,12,27),(24,12,28),(24,12,29),(24,12,30),(24,12,31),(24,12,32),(24,12,33),(24,12,34),(24,12,35),(24,24,48),(36,2,38),(36,4,40),(36,6,42),(36,12,48),(36,24,60),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1095
  · exact T7_1096
  · exact T7_1097
  · exact T7_1098
  · exact T7_1099
  · exact T7_1100
  · exact T7_1101
  · exact T7_1102
  · exact T7_1103
  · exact T7_1104
  · exact T7_1105
  · exact T7_1106
  · exact T7_1107
  · exact T7_1108
  · exact T7_1109
  · exact T7_1110
  · exact T7_1111
  · exact T7_1112
  · exact T7_1113
  · exact T7_1114
  · exact T7_1115
  · exact T7_1116
  · exact T7_1117
  · exact T7_1118
  · exact T7_1119
  · exact T7_1120
  · exact T7_1121
  · exact T7_1122
  · exact T7_1123
  · exact T7_1124
  · exact T7_1125
  · exact T7_1126
  · exact T7_1127
  · exact T7_1128
  · exact T7_1129
  · exact T7_1130
  · exact T7_1131
  · exact T7_1132
  · exact T7_1133
  · exact T7_1134
  · exact T7_1135
  · exact T7_1136
  · exact T7_1137
theorem T6_312 : sieve roster 2 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,48}) (ds:=[0,1,2,4,6,12,24,48]) (mx:=48) (k:=27) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,11),(12,4,16),(12,6,18),(12,12,11),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,2,26),(24,4,28),(24,6,30),(24,12,36),(24,24,11),(24,24,13),(24,24,14),(24,24,15),(24,24,16),(24,24,17),(24,24,18),(24,24,19),(24,24,20),(24,24,21),(24,24,22),(24,24,23),(24,24,25),(24,24,26),(24,24,28),(24,24,30),(24,24,36),(48,1,49),(48,2,50),(48,4,52),(48,6,54),(48,12,60),(48,24,72),(48,48,96)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1138
  · exact T7_1139
  · exact T7_1140
  · exact T7_1141
  · exact T7_1142
  · exact T7_1143
  · exact T7_1144
  · exact T7_1145
  · exact T7_1146
  · exact T7_1147
  · exact T7_1148
  · exact T7_1149
  · exact T7_1150
  · exact T7_1151
  · exact T7_1152
  · exact T7_1153
  · exact T7_1154
  · exact T7_1155
  · exact T7_1156
  · exact T7_1157
  · exact T7_1158
  · exact T7_1159
  · exact T7_1160
  · exact T7_1161
  · exact T7_1162
  · exact T7_1163
  · exact T7_1164
  · exact T7_1165
  · exact T7_1166
  · exact T7_1167
  · exact T7_1168
  · exact T7_1169
  · exact T7_1170
  · exact T7_1171
  · exact T7_1172
  · exact T7_1173
  · exact T7_1174
  · exact T7_1175
  · exact T7_1176
  · exact T7_1177
  · exact T7_1178
  · exact T7_1179
  · exact T7_1180
theorem T5_79 : sieve roster 3 [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24}) (ds:=[0,1,2,4,6,12,24]) (mx:=24) (k:=17) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,4,10),(6,6,9),(6,6,10),(6,6,11),(12,1,13),(12,2,14),(12,4,16),(12,6,18),(12,12,9),(12,12,10),(12,12,11),(12,12,13),(12,12,14),(12,12,16),(12,12,18),(24,1,25),(24,2,26),(24,4,28),(24,6,30),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_292
  · exact T6_293
  · exact T6_294
  · exact T6_295
  · exact T6_296
  · exact T6_297
  · exact T6_298
  · exact T6_299
  · exact T6_300
  · exact T6_301
  · exact T6_302
  · exact T6_303
  · exact T6_304
  · exact T6_305
  · exact T6_306
  · exact T6_307
  · exact T6_308
  · exact T6_309
  · exact T6_310
  · exact T6_311
  · exact T6_312
theorem row5_79 : sieve roster 3 [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_79
end GP79
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_130 : sieve roster 3 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := GP130.row5_130
theorem row5_145 : sieve roster 3 [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP145.row5_145
theorem row5_148 : sieve roster 3 [(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := GP148.row5_148
theorem row5_79 : sieve roster 3 [(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP79.row5_79
#print axioms row5_79
end MF25.ChapterSix.Table56
