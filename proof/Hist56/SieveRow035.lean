module
public import Hist56.GuidedBundle035_0
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- SieveRow035.lean
section
namespace MF25.ChapterSix.Table56
namespace GP27
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_254 : sieve roster 1 [(24,18,42),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,42}) (ds:=[0,1,2,3,6,12,18,24,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_255 : sieve roster 1 [(24,24,48),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,48}) (ds:=[0,1,2,3,6,12,18,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_262 : sieve roster 1 [(27,27,54),(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,27,54}) (ds:=[0,1,2,3,6,12,24,27,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_264 : sieve roster 1 [(24,24,48),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30,48}) (ds:=[0,1,2,3,6,12,24,30,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_266 : sieve roster 1 [(30,12,42),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30,42}) (ds:=[0,1,2,3,6,12,24,30,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_267 : sieve roster 1 [(30,24,54),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30,54}) (ds:=[0,1,2,3,6,12,24,30,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_268 : sieve roster 1 [(30,30,60),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30,60}) (ds:=[0,1,2,3,6,12,24,30,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_295 : sieve roster 1 [(24,12,30),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30,36}) (ds:=[0,1,2,3,6,12,24,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_301 : sieve roster 1 [(24,24,48),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36,48}) (ds:=[0,1,2,3,6,12,24,36,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_303 : sieve roster 1 [(36,6,42),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36,42}) (ds:=[0,1,2,3,6,12,24,36,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_304 : sieve roster 1 [(36,12,48),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36,48}) (ds:=[0,1,2,3,6,12,24,36,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_305 : sieve roster 1 [(36,24,60),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36,60}) (ds:=[0,1,2,3,6,12,24,36,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_27
theorem T7_306 : sieve roster 1 [(36,36,72),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36,72}) (ds:=[0,1,2,3,6,12,24,36,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_313 : sieve roster 1 [(12,12,18),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,48}) (ds:=[0,1,2,3,6,12,18,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_320 : sieve roster 1 [(24,6,30),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30,48}) (ds:=[0,1,2,3,6,12,24,30,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_321 : sieve roster 1 [(24,12,36),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36,48}) (ds:=[0,1,2,3,6,12,24,36,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_335 : sieve roster 1 [(24,24,27),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,27,48}) (ds:=[0,1,2,3,6,12,24,27,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_336 : sieve roster 1 [(24,24,30),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30,48}) (ds:=[0,1,2,3,6,12,24,30,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_337 : sieve roster 1 [(24,24,36),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36,48}) (ds:=[0,1,2,3,6,12,24,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_340 : sieve roster 1 [(48,6,54),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,48,54}) (ds:=[0,1,2,3,6,12,24,48,54]) (mx:=54) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_341 : sieve roster 1 [(48,12,60),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,48,60}) (ds:=[0,1,2,3,6,12,24,48,60]) (mx:=60) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_342 : sieve roster 1 [(48,24,72),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,48,72}) (ds:=[0,1,2,3,6,12,24,48,72]) (mx:=72) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_28
theorem T7_343 : sieve roster 1 [(48,48,96),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,48,96}) (ds:=[0,1,2,3,6,12,24,48,96]) (mx:=96) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_81 : sieve roster 2 [(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24}) (ds:=[0,1,2,3,6,12,18,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_230
  · exact T7_231
  · exact T7_232
  · exact T7_233
theorem T6_85 : sieve roster 2 [(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,14,24}) (ds:=[0,1,2,3,6,12,14,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(24,6,30),(24,12,36),(24,14,38),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact T7_240
  · exact T7_241
  · exact T7_242
  · exact T7_243
  · exact T7_244
theorem T6_86 : sieve roster 2 [(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,24}) (ds:=[0,1,2,3,6,12,15,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30),(24,6,30),(24,12,36),(24,15,39),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact T7_245
  · exact T7_246
  · exact T7_247
  · exact T7_248
  · exact T7_249
theorem T6_87 : sieve roster 2 [(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24}) (ds:=[0,1,2,3,6,12,18,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,30),(18,18,36),(24,6,30),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_250
  · exact T7_251
  · exact T7_252
  · exact T7_253
  · exact T7_254
  · exact T7_255
theorem T6_90 : sieve roster 2 [(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,27}) (ds:=[0,1,2,3,6,12,24,27]) (mx:=27) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,24,48),(27,12,39),(27,24,51),(27,27,54)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_259
  · exact T7_260
  · exact T7_261
  · exact T7_262
theorem T6_91 : sieve roster 2 [(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,30}) (ds:=[0,1,2,3,6,12,24,30]) (mx:=30) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(24,12,36),(24,24,48),(30,6,36),(30,12,42),(30,24,54),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_263
  · exact T7_264
  · exact T7_265
  · exact T7_266
  · exact T7_267
  · exact T7_268
theorem T6_92 : sieve roster 2 [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,36}) (ds:=[0,1,2,3,6,12,24,36]) (mx:=36) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,6,30),(24,12,14),(24,12,15),(24,12,16),(24,12,17),(24,12,18),(24,12,19),(24,12,20),(24,12,21),(24,12,22),(24,12,23),(24,12,25),(24,12,26),(24,12,27),(24,12,28),(24,12,29),(24,12,30),(24,12,31),(24,12,32),(24,12,33),(24,12,34),(24,12,35),(24,24,48),(36,3,39),(36,6,42),(36,12,48),(36,24,60),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_269
  · exact T7_270
  · exact T7_271
  · exact T7_272
  · exact T7_273
  · exact T7_274
  · exact T7_275
  · exact T7_276
  · exact T7_277
  · exact T7_278
  · exact T7_279
  · exact T7_280
  · exact T7_281
  · exact T7_282
  · exact T7_283
  · exact T7_284
  · exact T7_285
  · exact T7_286
  · exact T7_287
  · exact T7_288
  · exact T7_289
  · exact T7_290
  · exact T7_291
  · exact T7_292
  · exact T7_293
  · exact T7_294
  · exact T7_295
  · exact T7_296
  · exact T7_297
  · exact T7_298
  · exact T7_299
  · exact T7_300
  · exact T7_301
  · exact T7_302
  · exact T7_303
  · exact T7_304
  · exact T7_305
  · exact T7_306
theorem T6_93 : sieve roster 2 [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24,48}) (ds:=[0,1,2,3,6,12,24,48]) (mx:=48) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,6,18),(12,12,13),(12,12,14),(12,12,15),(12,12,16),(12,12,17),(12,12,18),(12,12,19),(12,12,20),(12,12,21),(12,12,22),(12,12,23),(24,3,27),(24,6,30),(24,12,36),(24,24,13),(24,24,14),(24,24,15),(24,24,16),(24,24,17),(24,24,18),(24,24,19),(24,24,20),(24,24,21),(24,24,22),(24,24,23),(24,24,25),(24,24,26),(24,24,27),(24,24,30),(24,24,36),(48,2,50),(48,3,51),(48,6,54),(48,12,60),(48,24,72),(48,48,96)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_307
  · exact T7_308
  · exact T7_309
  · exact T7_310
  · exact T7_311
  · exact T7_312
  · exact T7_313
  · exact T7_314
  · exact T7_315
  · exact T7_316
  · exact T7_317
  · exact T7_318
  · exact T7_319
  · exact T7_320
  · exact T7_321
  · exact T7_322
  · exact T7_323
  · exact T7_324
  · exact T7_325
  · exact T7_326
  · exact T7_327
  · exact T7_328
  · exact T7_329
  · exact T7_330
  · exact T7_331
  · exact T7_332
  · exact T7_333
  · exact T7_334
  · exact T7_335
  · exact T7_336
  · exact T7_337
  · exact T7_338
  · exact T7_339
  · exact T7_340
  · exact T7_341
  · exact T7_342
  · exact T7_343
theorem T5_27 : sieve roster 3 [(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,24}) (ds:=[0,1,2,3,6,12,24]) (mx:=24) (k:=16) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,10),(6,6,11),(12,2,14),(12,3,15),(12,6,18),(12,12,10),(12,12,11),(12,12,13),(12,12,14),(12,12,15),(12,12,18),(24,1,25),(24,2,26),(24,3,27),(24,6,30),(24,12,36),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_77
  · exact T6_78
  · exact T6_79
  · exact T6_80
  · exact T6_81
  · exact T6_82
  · exact T6_83
  · exact T6_84
  · exact T6_85
  · exact T6_86
  · exact T6_87
  · exact T6_88
  · exact T6_89
  · exact T6_90
  · exact T6_91
  · exact T6_92
  · exact T6_93
theorem row5_27 : sieve roster 3 [(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := T5_27
end GP27
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP115
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,4,8),(2,2,4),(1,1,2)] ≤ 4 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8} 8 2 10 ≤ 3 := (cost_cut {0,1,2,4,8} 8 2 10 4 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,8}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,10} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,8,10} 10 10 20).trans (by decide +kernel)
theorem C2 : cash [(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := tab_cons (D:={0,1,2,4,8,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,8,10,20} 8 4 12 ≤ 5 := (cost_basic {0,1,2,4,8,10,20} 8 4 12).trans (by decide +kernel)
theorem C3 : cash [(8,4,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F2
theorem T6_437 : sieve roster 2 [(8,4,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,8,10,20} 10 2 12 ≤ 4 := (cost_cut {0,1,2,4,8,10,20} 10 2 12 4 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(10,2,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C4 F3
theorem T6_439 : sieve roster 2 [(10,2,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,8,10,20} 10 10 11 ≤ 5 := (cost_basic {0,1,2,4,8,10,20} 10 10 11).trans (by decide +kernel)
theorem C6 : cash [(10,10,11),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F4
theorem T6_442 : sieve roster 2 [(10,10,11),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem B0 : gpK [(10,10,13),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 13 [(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_444 : sieve roster 2 [(10,10,13),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem B1 : gpK [(10,10,15),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 15 [(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_446 : sieve roster 2 [(10,10,15),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B1
theorem F5 : fee56 {0,1,2,4,8,10,20} 20 1 21 ≤ 4 := (cost_cut {0,1,2,4,8,10,20} 20 1 21 2 (by decide +kernel)).trans (by decide +kernel)
theorem C7 : cash [(20,1,21),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C4 F5
theorem T6_449 : sieve roster 2 [(20,1,21),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,10,20} 20 2 22 ≤ 5 := (cost_cut {0,1,2,4,8,10,20} 20 2 22 4 (by decide +kernel)).trans (by decide +kernel)
theorem C8 : cash [(20,2,22),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F6
theorem T6_450 : sieve roster 2 [(20,2,22),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,10,20} 8 8 16 ≤ 6 := (cost_basic {0,1,2,4,8,10,20} 8 8 16).trans (by decide +kernel)
theorem C9 : cash [(8,8,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F7
theorem F8 : fee56 {0,1,2,4,8,10,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,8,10,16,20} 20 16 36).trans (by decide +kernel)
theorem C10 : cash [(20,16,36),(8,8,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C9 F8
theorem T7_1523 : sieve roster 1 [(20,16,36),(8,8,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,10,20} 10 4 14 ≤ 6 := (cost_basic {0,1,2,4,8,10,20} 10 4 14).trans (by decide +kernel)
theorem C11 : cash [(10,4,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F9
theorem F10 : fee56 {0,1,2,4,8,10,14,20} 20 14 34 ≤ 11 := (cost_basic {0,1,2,4,8,10,14,20} 20 14 34).trans (by decide +kernel)
theorem C12 : cash [(20,14,34),(10,4,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,20}) (by decide +kernel) C11 F10
theorem T7_1526 : sieve roster 1 [(20,14,34),(10,4,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,8,10,20} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,20} 10 8 18).trans (by decide +kernel)
theorem C13 : cash [(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F11
theorem F12 : fee56 {0,1,2,4,8,10,18,20} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,8,10,18,20} 18 18 36).trans (by decide +kernel)
theorem C14 : cash [(18,18,36),(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C13 F12
theorem T7_1528 : sieve roster 1 [(18,18,36),(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,8,10,18,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,8,10,18,20} 20 10 30).trans (by decide +kernel)
theorem C15 : cash [(20,10,30),(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C13 F13
theorem T7_1529 : sieve roster 1 [(20,10,30),(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,10,20} 10 10 12 ≤ 6 := (cost_basic {0,1,2,4,8,10,20} 10 10 12).trans (by decide +kernel)
theorem C16 : cash [(10,10,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F14
theorem F15 : fee56 {0,1,2,4,8,10,12,20} 20 12 32 ≤ 11 := (cost_basic {0,1,2,4,8,10,12,20} 20 12 32).trans (by decide +kernel)
theorem C17 : cash [(20,12,32),(10,10,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,12,20}) (by decide +kernel) C16 F15
theorem T7_1533 : sieve roster 1 [(20,12,32),(10,10,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,10,20} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,8,10,20} 10 10 14).trans (by decide +kernel)
theorem C18 : cash [(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F16
theorem F17 : fee56 {0,1,2,4,8,10,14,20} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,8,10,14,20} 14 14 28).trans (by decide +kernel)
theorem C19 : cash [(14,14,28),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,20}) (by decide +kernel) C18 F17
theorem T7_1538 : sieve roster 1 [(14,14,28),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem C20 : cash [(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C4 F16
theorem F18 : fee56 {0,1,2,4,8,10,14,20} 20 8 28 ≤ 9 := (cost_basic {0,1,2,4,8,10,14,20} 20 8 28).trans (by decide +kernel)
theorem C21 : cash [(20,8,28),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,20}) (by decide +kernel) C20 F18
theorem T7_1539 : sieve roster 1 [(20,8,28),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,10,14,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,8,10,14,20} 20 10 30).trans (by decide +kernel)
theorem C22 : cash [(20,10,30),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,14,20}) (by decide +kernel) C18 F19
theorem T7_1540 : sieve roster 1 [(20,10,30),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,10,20} 10 10 16 ≤ 7 := (cost_forced {0,1,2,4,8,10,20} 10 10 16).trans (by decide +kernel)
theorem C23 : cash [(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F20
theorem F21 : fee56 {0,1,2,4,8,10,16,20} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,20} 16 16 32).trans (by decide +kernel)
theorem C24 : cash [(16,16,32),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C23 F21
theorem T7_1548 : sieve roster 1 [(16,16,32),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem C25 : cash [(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C4 F20
theorem F22 : fee56 {0,1,2,4,8,10,16,20} 20 8 28 ≤ 9 := (cost_basic {0,1,2,4,8,10,16,20} 20 8 28).trans (by decide +kernel)
theorem C26 : cash [(20,8,28),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C25 F22
theorem T7_1549 : sieve roster 1 [(20,8,28),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,10,16,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,8,10,16,20} 20 10 30).trans (by decide +kernel)
theorem C27 : cash [(20,10,30),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C23 F23
theorem T7_1550 : sieve roster 1 [(20,10,30),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,8,10,20} 10 10 18 ≤ 8 := (cost_basic {0,1,2,4,8,10,20} 10 10 18).trans (by decide +kernel)
theorem C28 : cash [(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F24
theorem F25 : fee56 {0,1,2,4,8,10,18,20} 18 10 28 ≤ 9 := (cost_basic {0,1,2,4,8,10,18,20} 18 10 28).trans (by decide +kernel)
theorem C29 : cash [(18,10,28),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C28 F25
theorem T7_1553 : sieve roster 1 [(18,10,28),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,10,18,20} 20 8 28 ≤ 9 := (cost_basic {0,1,2,4,8,10,18,20} 20 8 28).trans (by decide +kernel)
theorem C30 : cash [(20,8,28),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C28 F26
theorem T7_1555 : sieve roster 1 [(20,8,28),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,10,20} 20 4 24 ≤ 7 := (cost_basic {0,1,2,4,8,10,20} 20 4 24).trans (by decide +kernel)
theorem C31 : cash [(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F27
theorem F28 : fee56 {0,1,2,4,8,10,20,24} 20 20 40 ≤ 10 := (cost_basic {0,1,2,4,8,10,20,24} 20 20 40).trans (by decide +kernel)
theorem C32 : cash [(20,20,40),(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,24}) (by decide +kernel) C31 F28
theorem T7_1562 : sieve roster 1 [(20,20,40),(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,8,10,20,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,8,10,20,24} 24 10 34).trans (by decide +kernel)
theorem C33 : cash [(24,10,34),(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,24}) (by decide +kernel) C31 F29
theorem T7_1563 : sieve roster 1 [(24,10,34),(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,10,20} 20 8 28 ≤ 8 := (cost_basic {0,1,2,4,8,10,20} 20 8 28).trans (by decide +kernel)
theorem C34 : cash [(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F30
theorem F31 : fee56 {0,1,2,4,8,10,20,28} 20 10 30 ≤ 9 := (cost_basic {0,1,2,4,8,10,20,28} 20 10 30).trans (by decide +kernel)
theorem C35 : cash [(20,10,30),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,28}) (by decide +kernel) C34 F31
theorem T7_1566 : sieve roster 1 [(20,10,30),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,10,20,28} 28 8 36 ≤ 9 := (cost_basic {0,1,2,4,8,10,20,28} 28 8 36).trans (by decide +kernel)
theorem C36 : cash [(28,8,36),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,28}) (by decide +kernel) C34 F32
theorem T7_1568 : sieve roster 1 [(28,8,36),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem C37 : cash [(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F33 : fee56 {0,1,2,4,8,10,20,30} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,30} 10 10 14).trans (by decide +kernel)
theorem C38 : cash [(10,10,14),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F33
theorem T7_1572 : sieve roster 1 [(10,10,14),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,10,20,30} 10 10 15 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,30} 10 10 15).trans (by decide +kernel)
theorem C39 : cash [(10,10,15),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F34
theorem T7_1573 : sieve roster 1 [(10,10,15),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,10,20,30} 10 10 16 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,30} 10 10 16).trans (by decide +kernel)
theorem C40 : cash [(10,10,16),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F35
theorem T7_1574 : sieve roster 1 [(10,10,16),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,8,10,20,30} 10 10 17 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,30} 10 10 17).trans (by decide +kernel)
theorem C41 : cash [(10,10,17),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F36
theorem T7_1575 : sieve roster 1 [(10,10,17),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,10,20} 20 10 30 ≤ 9 := (cost_basic {0,1,2,4,8,10,20} 20 10 30).trans (by decide +kernel)
theorem C42 : cash [(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F37
theorem F38 : fee56 {0,1,2,4,8,10,20,30} 10 10 18 ≤ 8 := (cost_basic {0,1,2,4,8,10,20,30} 10 10 18).trans (by decide +kernel)
theorem C43 : cash [(10,10,18),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F38
theorem T7_1576 : sieve roster 1 [(10,10,18),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,8,10,20,30} 10 10 19 ≤ 8 := (cost_basic {0,1,2,4,8,10,20,30} 10 10 19).trans (by decide +kernel)
theorem C44 : cash [(10,10,19),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F39
theorem T7_1577 : sieve roster 1 [(10,10,19),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,8,10,20,30} 20 8 28 ≤ 8 := (cost_basic {0,1,2,4,8,10,20,30} 20 8 28).trans (by decide +kernel)
theorem C45 : cash [(20,8,28),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F40
theorem T7_1578 : sieve roster 1 [(20,8,28),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,8,10,20,30} 20 10 14 ≤ 4 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 14).trans (by decide +kernel)
theorem C46 : cash [(20,10,14),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F41
theorem T7_1579 : sieve roster 1 [(20,10,14),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,4,8,10,20,30} 20 10 15 ≤ 4 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 15).trans (by decide +kernel)
theorem C47 : cash [(20,10,15),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F42
theorem T7_1580 : sieve roster 1 [(20,10,15),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,8,10,20,30} 20 10 16 ≤ 4 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 16).trans (by decide +kernel)
theorem C48 : cash [(20,10,16),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F43
theorem T7_1581 : sieve roster 1 [(20,10,16),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem F44 : fee56 {0,1,2,4,8,10,20,30} 20 10 17 ≤ 4 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 17).trans (by decide +kernel)
theorem C49 : cash [(20,10,17),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F44
theorem T7_1582 : sieve roster 1 [(20,10,17),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F45 : fee56 {0,1,2,4,8,10,20,30} 20 10 18 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 18).trans (by decide +kernel)
theorem C50 : cash [(20,10,18),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F45
theorem T7_1583 : sieve roster 1 [(20,10,18),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,8,10,20,30} 20 10 19 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 19).trans (by decide +kernel)
theorem C51 : cash [(20,10,19),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F46
theorem T7_1584 : sieve roster 1 [(20,10,19),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,8,10,20,30} 20 10 21 ≤ 6 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 21).trans (by decide +kernel)
theorem C52 : cash [(20,10,21),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F47
theorem T7_1585 : sieve roster 1 [(20,10,21),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,8,10,20,30} 20 10 22 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 22).trans (by decide +kernel)
theorem C53 : cash [(20,10,22),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F48
theorem T7_1586 : sieve roster 1 [(20,10,22),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,8,10,20,30} 20 10 23 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 23).trans (by decide +kernel)
theorem C54 : cash [(20,10,23),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C37 F49
theorem T7_1587 : sieve roster 1 [(20,10,23),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,8,10,20,30} 20 10 24 ≤ 8 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 24).trans (by decide +kernel)
theorem C55 : cash [(20,10,24),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F50
theorem T7_1588 : sieve roster 1 [(20,10,24),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,8,10,20,30} 20 10 25 ≤ 8 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 25).trans (by decide +kernel)
theorem C56 : cash [(20,10,25),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F51
theorem T7_1589 : sieve roster 1 [(20,10,25),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F52 : fee56 {0,1,2,4,8,10,20,30} 20 10 26 ≤ 8 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 26).trans (by decide +kernel)
theorem C57 : cash [(20,10,26),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F52
theorem T7_1590 : sieve roster 1 [(20,10,26),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F53 : fee56 {0,1,2,4,8,10,20,30} 20 10 27 ≤ 8 := (cost_forced {0,1,2,4,8,10,20,30} 20 10 27).trans (by decide +kernel)
theorem C58 : cash [(20,10,27),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F53
theorem T7_1591 : sieve roster 1 [(20,10,27),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem B2 : gpK [(20,10,29),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 29 [(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1593 : sieve roster 1 [(20,10,29),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem F54 : fee56 {0,1,2,4,8,10,20,30} 30 4 34 ≤ 8 := (cost_basic {0,1,2,4,8,10,20,30} 30 4 34).trans (by decide +kernel)
theorem C59 : cash [(30,4,34),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,30}) (by decide +kernel) C42 F54
theorem T7_1595 : sieve roster 1 [(30,4,34),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F55 : fee56 {0,1,2,4,8,10,20} 20 20 40 ≤ 10 := (cost_basic {0,1,2,4,8,10,20} 20 20 40).trans (by decide +kernel)
theorem C60 : cash [(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,4,8,10,20}) (by decide +kernel) C2 F55
theorem F56 : fee56 {0,1,2,4,8,10,20,40} 10 8 18 ≤ 7 := (cost_basic {0,1,2,4,8,10,20,40} 10 8 18).trans (by decide +kernel)
theorem C61 : cash [(10,8,18),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F56
theorem T7_1600 : sieve roster 1 [(10,8,18),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C61 _) _) (by decide +kernel))
theorem C62 : cash [(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F57 : fee56 {0,1,2,4,8,10,20,40} 10 10 13 ≤ 6 := (cost_forced {0,1,2,4,8,10,20,40} 10 10 13).trans (by decide +kernel)
theorem C63 : cash [(10,10,13),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F57
theorem T7_1601 : sieve roster 1 [(10,10,13),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C63 _) _) (by decide +kernel))
theorem F58 : fee56 {0,1,2,4,8,10,20,40} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,40} 10 10 14).trans (by decide +kernel)
theorem C64 : cash [(10,10,14),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F58
theorem T7_1602 : sieve roster 1 [(10,10,14),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C64 _) _) (by decide +kernel))
theorem F59 : fee56 {0,1,2,4,8,10,20,40} 10 10 15 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,40} 10 10 15).trans (by decide +kernel)
theorem C65 : cash [(10,10,15),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F59
theorem T7_1603 : sieve roster 1 [(10,10,15),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C65 _) _) (by decide +kernel))
theorem F60 : fee56 {0,1,2,4,8,10,20,40} 10 10 16 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,40} 10 10 16).trans (by decide +kernel)
theorem C66 : cash [(10,10,16),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F60
theorem T7_1604 : sieve roster 1 [(10,10,16),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C66 _) _) (by decide +kernel))
theorem F61 : fee56 {0,1,2,4,8,10,20,40} 10 10 17 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,40} 10 10 17).trans (by decide +kernel)
theorem C67 : cash [(10,10,17),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F61
theorem T7_1605 : sieve roster 1 [(10,10,17),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C67 _) _) (by decide +kernel))
theorem B3 : gpK [(10,10,19),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 19 [(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1607 : sieve roster 1 [(10,10,19),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem F62 : fee56 {0,1,2,4,8,10,20,40} 20 4 24 ≤ 7 := (cost_basic {0,1,2,4,8,10,20,40} 20 4 24).trans (by decide +kernel)
theorem C68 : cash [(20,4,24),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F62
theorem T7_1608 : sieve roster 1 [(20,4,24),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C68 _) _) (by decide +kernel))
theorem F63 : fee56 {0,1,2,4,8,10,20,40} 20 20 13 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 13).trans (by decide +kernel)
theorem C69 : cash [(20,20,13),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F63
theorem T7_1611 : sieve roster 1 [(20,20,13),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C69 _) _) (by decide +kernel))
theorem F64 : fee56 {0,1,2,4,8,10,20,40} 20 20 14 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 14).trans (by decide +kernel)
theorem C70 : cash [(20,20,14),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F64
theorem T7_1612 : sieve roster 1 [(20,20,14),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C70 _) _) (by decide +kernel))
theorem F65 : fee56 {0,1,2,4,8,10,20,40} 20 20 15 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 15).trans (by decide +kernel)
theorem C71 : cash [(20,20,15),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F65
theorem T7_1613 : sieve roster 1 [(20,20,15),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C71 _) _) (by decide +kernel))
theorem F66 : fee56 {0,1,2,4,8,10,20,40} 20 20 16 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 16).trans (by decide +kernel)
theorem C72 : cash [(20,20,16),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F66
theorem T7_1614 : sieve roster 1 [(20,20,16),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C72 _) _) (by decide +kernel))
theorem F67 : fee56 {0,1,2,4,8,10,20,40} 20 20 17 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 17).trans (by decide +kernel)
theorem C73 : cash [(20,20,17),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F67
theorem T7_1615 : sieve roster 1 [(20,20,17),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C73 _) _) (by decide +kernel))
theorem F68 : fee56 {0,1,2,4,8,10,20,40} 20 20 18 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 18).trans (by decide +kernel)
theorem C74 : cash [(20,20,18),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F68
theorem T7_1616 : sieve roster 1 [(20,20,18),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C74 _) _) (by decide +kernel))
theorem F69 : fee56 {0,1,2,4,8,10,20,40} 20 20 19 ≤ 5 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 19).trans (by decide +kernel)
theorem C75 : cash [(20,20,19),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F69
theorem T7_1617 : sieve roster 1 [(20,20,19),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C75 _) _) (by decide +kernel))
theorem F70 : fee56 {0,1,2,4,8,10,20,40} 20 20 21 ≤ 6 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 21).trans (by decide +kernel)
theorem C76 : cash [(20,20,21),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F70
theorem T7_1618 : sieve roster 1 [(20,20,21),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C76 _) _) (by decide +kernel))
theorem F71 : fee56 {0,1,2,4,8,10,20,40} 20 20 22 ≤ 7 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 22).trans (by decide +kernel)
theorem C77 : cash [(20,20,22),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F71
theorem T7_1619 : sieve roster 1 [(20,20,22),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C77 _) _) (by decide +kernel))
theorem F72 : fee56 {0,1,2,4,8,10,20,40} 40 2 42 ≤ 6 := (cost_cut {0,1,2,4,8,10,20,40} 40 2 42 4 (by decide +kernel)).trans (by decide +kernel)
theorem C78 : cash [(40,2,42),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C62 F72
theorem T7_1623 : sieve roster 1 [(40,2,42),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C78 _) _) (by decide +kernel))
theorem C79 : cash [(20,16,36),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C23 F8
theorem F73 : fee56 {0,1,2,4,8,10,16,20,36} 36 20 56 ≤ 13 := (cost_basic {0,1,2,4,8,10,16,20,36} 36 20 56).trans (by decide +kernel)
theorem C80 : cash [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,16,20,36}) (by decide +kernel) C79 F73
theorem L8_393 : sieve roster 0 [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C80 (by decide +kernel)
theorem F74 : fee56 {0,1,2,4,8,10,16,20} 20 20 40 ≤ 12 := (cost_basic {0,1,2,4,8,10,16,20} 20 20 40).trans (by decide +kernel)
theorem C81 : cash [(20,20,40),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,10,16,20}) (by decide +kernel) C23 F74
theorem F75 : fee56 {0,1,2,4,8,10,16,20,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,10,16,20,40} 40 16 56).trans (by decide +kernel)
theorem C82 : cash [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,16,20,40}) (by decide +kernel) C81 F75
theorem L8_394 : sieve roster 0 [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C82 (by decide +kernel)
theorem C83 : cash [(18,18,36),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C28 F12
theorem F76 : fee56 {0,1,2,4,8,10,18,20,36} 36 20 56 ≤ 13 := (cost_basic {0,1,2,4,8,10,18,20,36} 36 20 56).trans (by decide +kernel)
theorem C84 : cash [(36,20,56),(18,18,36),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,18,20,36}) (by decide +kernel) C83 F76
theorem L8_396 : sieve roster 0 [(36,20,56),(18,18,36),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C84 (by decide +kernel)
theorem F77 : fee56 {0,1,2,4,8,10,18,20} 20 18 38 ≤ 11 := (cost_basic {0,1,2,4,8,10,18,20} 20 18 38).trans (by decide +kernel)
theorem C85 : cash [(20,18,38),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,10,18,20}) (by decide +kernel) C28 F77
theorem F78 : fee56 {0,1,2,4,8,10,18,20,38} 38 18 56 ≤ 12 := (cost_basic {0,1,2,4,8,10,18,20,38} 38 18 56).trans (by decide +kernel)
theorem C86 : cash [(38,18,56),(20,18,38),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,18,20,38}) (by decide +kernel) C85 F78
theorem L8_398 : sieve roster 0 [(38,18,56),(20,18,38),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C86 (by decide +kernel)
theorem C87 : cash [(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem L8_399 : sieve roster 0 [(28,28,56),(28,20,48),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_400 : sieve roster 0 [(28,20,48),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_401 : sieve roster 0 [(28,28,17),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_402 : sieve roster 0 [(28,28,18),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_403 : sieve roster 0 [(28,28,19),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_404 : sieve roster 0 [(28,28,21),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_405 : sieve roster 0 [(28,28,22),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_406 : sieve roster 0 [(28,28,23),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_407 : sieve roster 0 [(28,28,24),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_408 : sieve roster 0 [(28,28,25),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_409 : sieve roster 0 [(28,28,26),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_410 : sieve roster 0 [(28,28,27),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_411 : sieve roster 0 [(28,28,29),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_412 : sieve roster 0 [(28,28,30),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_413 : sieve roster 0 [(28,28,31),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_414 : sieve roster 0 [(28,28,32),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_415 : sieve roster 0 [(28,28,33),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_416 : sieve roster 0 [(28,28,34),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_417 : sieve roster 0 [(28,28,35),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_418 : sieve roster 0 [(28,28,36),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_419 : sieve roster 0 [(28,28,37),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_420 : sieve roster 0 [(28,28,38),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_421 : sieve roster 0 [(28,28,39),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_422 : sieve roster 0 [(28,28,40),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_423 : sieve roster 0 [(28,28,48),(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F79 : fee56 {0,1,2,4,8,10,20,40} 20 20 28 ≤ 9 := (cost_forced {0,1,2,4,8,10,20,40} 20 20 28).trans (by decide +kernel)
theorem C88 : cash [(20,20,28),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,10,20,40}) (by decide +kernel) C60 F79
theorem F80 : fee56 {0,1,2,4,8,10,20,28,40} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,8,10,20,28,40} 28 28 56).trans (by decide +kernel)
theorem C89 : cash [(28,28,56),(20,20,28),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,10,20,28,40}) (by decide +kernel) C88 F80
theorem L8_426 : sieve roster 0 [(28,28,56),(20,20,28),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C89 (by decide +kernel)
theorem L8_427 : sieve roster 0 [(40,20,56),(40,20,60),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1524 : sieve roster 1 [(20,20,40),(8,8,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,40}) (ds:=[0,1,2,4,8,10,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1527 : sieve roster 1 [(20,20,40),(10,4,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,20,40}) (ds:=[0,1,2,4,8,10,14,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1530 : sieve roster 1 [(20,18,38),(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,38}) (ds:=[0,1,2,4,8,10,18,20,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1531 : sieve roster 1 [(20,20,40),(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,40}) (ds:=[0,1,2,4,8,10,18,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1534 : sieve roster 1 [(20,20,40),(10,10,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20,40}) (ds:=[0,1,2,4,8,10,12,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1541 : sieve roster 1 [(20,14,34),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,20,34}) (ds:=[0,1,2,4,8,10,14,20,34]) (mx:=34) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1542 : sieve roster 1 [(20,20,40),(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,20,40}) (ds:=[0,1,2,4,8,10,14,20,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1551 : sieve roster 1 [(20,16,36),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,36}) (ds:=[0,1,2,4,8,10,16,20,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_393
end GP115
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP115
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_1552 : sieve roster 1 [(20,20,40),(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20,40}) (ds:=[0,1,2,4,8,10,16,20,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_394
theorem T7_1554 : sieve roster 1 [(18,18,36),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,36}) (ds:=[0,1,2,4,8,10,18,20,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_396
theorem T7_1556 : sieve roster 1 [(20,10,30),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,30}) (ds:=[0,1,2,4,8,10,18,20,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1557 : sieve roster 1 [(20,18,38),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,38}) (ds:=[0,1,2,4,8,10,18,20,38]) (mx:=38) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(38,18,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_398
theorem T7_1558 : sieve roster 1 [(20,20,40),(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,40}) (ds:=[0,1,2,4,8,10,18,20,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1564 : sieve roster 1 [(24,20,44),(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,24,44}) (ds:=[0,1,2,4,8,10,20,24,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1565 : sieve roster 1 [(24,24,48),(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,24,48}) (ds:=[0,1,2,4,8,10,20,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1567 : sieve roster 1 [(20,20,40),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28,40}) (ds:=[0,1,2,4,8,10,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1569 : sieve roster 1 [(28,10,38),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28,38}) (ds:=[0,1,2,4,8,10,20,28,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1570 : sieve roster 1 [(28,20,48),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28,48}) (ds:=[0,1,2,4,8,10,20,28,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_399
theorem T7_1571 : sieve roster 1 [(28,28,56),(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28,56}) (ds:=[0,1,2,4,8,10,20,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,20,48),(28,28,17),(28,28,18),(28,28,19),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,33),(28,28,34),(28,28,35),(28,28,36),(28,28,37),(28,28,38),(28,28,39),(28,28,40),(28,28,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_400
  · exact L8_401
  · exact L8_402
  · exact L8_403
  · exact L8_404
  · exact L8_405
  · exact L8_406
  · exact L8_407
  · exact L8_408
  · exact L8_409
  · exact L8_410
  · exact L8_411
  · exact L8_412
  · exact L8_413
  · exact L8_414
  · exact L8_415
  · exact L8_416
  · exact L8_417
  · exact L8_418
  · exact L8_419
  · exact L8_420
  · exact L8_421
  · exact L8_422
  · exact L8_423
theorem T7_1592 : sieve roster 1 [(20,10,28),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28,30}) (ds:=[0,1,2,4,8,10,20,28,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1594 : sieve roster 1 [(20,20,40),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30,40}) (ds:=[0,1,2,4,8,10,20,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1596 : sieve roster 1 [(30,8,38),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30,38}) (ds:=[0,1,2,4,8,10,20,30,38]) (mx:=38) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1597 : sieve roster 1 [(30,10,40),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30,40}) (ds:=[0,1,2,4,8,10,20,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1598 : sieve roster 1 [(30,20,50),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30,50}) (ds:=[0,1,2,4,8,10,20,30,50]) (mx:=50) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1599 : sieve roster 1 [(30,30,60),(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30,60}) (ds:=[0,1,2,4,8,10,20,30,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1606 : sieve roster 1 [(10,10,18),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20,40}) (ds:=[0,1,2,4,8,10,18,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1609 : sieve roster 1 [(20,8,28),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28,40}) (ds:=[0,1,2,4,8,10,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1610 : sieve roster 1 [(20,10,30),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30,40}) (ds:=[0,1,2,4,8,10,20,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1620 : sieve roster 1 [(20,20,24),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,24,40}) (ds:=[0,1,2,4,8,10,20,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1621 : sieve roster 1 [(20,20,28),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28,40}) (ds:=[0,1,2,4,8,10,20,28,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_426
theorem T7_1622 : sieve roster 1 [(20,20,30),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30,40}) (ds:=[0,1,2,4,8,10,20,30,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1624 : sieve roster 1 [(40,4,44),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,40,44}) (ds:=[0,1,2,4,8,10,20,40,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1625 : sieve roster 1 [(40,8,48),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,40,48}) (ds:=[0,1,2,4,8,10,20,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1626 : sieve roster 1 [(40,10,50),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,40,50}) (ds:=[0,1,2,4,8,10,20,40,50]) (mx:=50) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1627 : sieve roster 1 [(40,20,60),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,40,60}) (ds:=[0,1,2,4,8,10,20,40,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_427
theorem T7_1628 : sieve roster 1 [(40,40,80),(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,40,80}) (ds:=[0,1,2,4,8,10,20,40,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_438 : sieve roster 2 [(8,8,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20}) (ds:=[0,1,2,4,8,10,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1523
  · exact T7_1524
theorem T6_440 : sieve roster 2 [(10,4,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,20}) (ds:=[0,1,2,4,8,10,14,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1526
  · exact T7_1527
theorem T6_441 : sieve roster 2 [(10,8,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20}) (ds:=[0,1,2,4,8,10,18,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(20,10,30),(20,18,38),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1528
  · exact T7_1529
  · exact T7_1530
  · exact T7_1531
theorem T6_443 : sieve roster 2 [(10,10,12),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20}) (ds:=[0,1,2,4,8,10,12,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1533
  · exact T7_1534
theorem T6_445 : sieve roster 2 [(10,10,14),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,14,20}) (ds:=[0,1,2,4,8,10,14,20]) (mx:=20) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(20,8,28),(20,10,30),(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact T7_1538
  · exact T7_1539
  · exact T7_1540
  · exact T7_1541
  · exact T7_1542
theorem T6_447 : sieve roster 2 [(10,10,16),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,16,20}) (ds:=[0,1,2,4,8,10,16,20]) (mx:=20) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,8,28),(20,10,30),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact T7_1548
  · exact T7_1549
  · exact T7_1550
  · exact T7_1551
  · exact T7_1552
theorem T6_448 : sieve roster 2 [(10,10,18),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,18,20}) (ds:=[0,1,2,4,8,10,18,20]) (mx:=20) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,10,28),(18,18,36),(20,8,28),(20,10,30),(20,18,38),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1553
  · exact T7_1554
  · exact T7_1555
  · exact T7_1556
  · exact T7_1557
  · exact T7_1558
theorem T6_451 : sieve roster 2 [(20,4,24),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,24}) (ds:=[0,1,2,4,8,10,20,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(24,10,34),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1562
  · exact T7_1563
  · exact T7_1564
  · exact T7_1565
theorem T6_452 : sieve roster 2 [(20,8,28),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,28}) (ds:=[0,1,2,4,8,10,20,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,10,30),(20,20,40),(28,8,36),(28,10,38),(28,20,48),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1566
  · exact T7_1567
  · exact T7_1568
  · exact T7_1569
  · exact T7_1570
  · exact T7_1571
theorem T6_453 : sieve roster 2 [(20,10,30),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,30}) (ds:=[0,1,2,4,8,10,20,30]) (mx:=30) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,14),(10,10,15),(10,10,16),(10,10,17),(10,10,18),(10,10,19),(20,8,28),(20,10,14),(20,10,15),(20,10,16),(20,10,17),(20,10,18),(20,10,19),(20,10,21),(20,10,22),(20,10,23),(20,10,24),(20,10,25),(20,10,26),(20,10,27),(20,10,28),(20,10,29),(20,20,40),(30,4,34),(30,8,38),(30,10,40),(30,20,50),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1572
  · exact T7_1573
  · exact T7_1574
  · exact T7_1575
  · exact T7_1576
  · exact T7_1577
  · exact T7_1578
  · exact T7_1579
  · exact T7_1580
  · exact T7_1581
  · exact T7_1582
  · exact T7_1583
  · exact T7_1584
  · exact T7_1585
  · exact T7_1586
  · exact T7_1587
  · exact T7_1588
  · exact T7_1589
  · exact T7_1590
  · exact T7_1591
  · exact T7_1592
  · exact T7_1593
  · exact T7_1594
  · exact T7_1595
  · exact T7_1596
  · exact T7_1597
  · exact T7_1598
  · exact T7_1599
theorem T6_454 : sieve roster 2 [(20,20,40),(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20,40}) (ds:=[0,1,2,4,8,10,20,40]) (mx:=40) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,8,18),(10,10,13),(10,10,14),(10,10,15),(10,10,16),(10,10,17),(10,10,18),(10,10,19),(20,4,24),(20,8,28),(20,10,30),(20,20,13),(20,20,14),(20,20,15),(20,20,16),(20,20,17),(20,20,18),(20,20,19),(20,20,21),(20,20,22),(20,20,24),(20,20,28),(20,20,30),(40,2,42),(40,4,44),(40,8,48),(40,10,50),(40,20,60),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1600
  · exact T7_1601
  · exact T7_1602
  · exact T7_1603
  · exact T7_1604
  · exact T7_1605
  · exact T7_1606
  · exact T7_1607
  · exact T7_1608
  · exact T7_1609
  · exact T7_1610
  · exact T7_1611
  · exact T7_1612
  · exact T7_1613
  · exact T7_1614
  · exact T7_1615
  · exact T7_1616
  · exact T7_1617
  · exact T7_1618
  · exact T7_1619
  · exact T7_1620
  · exact T7_1621
  · exact T7_1622
  · exact T7_1623
  · exact T7_1624
  · exact T7_1625
  · exact T7_1626
  · exact T7_1627
  · exact T7_1628
theorem T5_115 : sieve roster 3 [(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,20}) (ds:=[0,1,2,4,8,10,20]) (mx:=20) (k:=16) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,12),(8,8,16),(10,2,12),(10,4,14),(10,8,18),(10,10,11),(10,10,12),(10,10,13),(10,10,14),(10,10,15),(10,10,16),(10,10,18),(20,1,21),(20,2,22),(20,4,24),(20,8,28),(20,10,30),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_437
  · exact T6_438
  · exact T6_439
  · exact T6_440
  · exact T6_441
  · exact T6_442
  · exact T6_443
  · exact T6_444
  · exact T6_445
  · exact T6_446
  · exact T6_447
  · exact T6_448
  · exact T6_449
  · exact T6_450
  · exact T6_451
  · exact T6_452
  · exact T6_453
  · exact T6_454
theorem row5_115 : sieve roster 3 [(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := T5_115
end GP115
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
theorem row5_67 : sieve roster 3 [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := GP67.row5_67
theorem row5_78 : sieve roster 3 [(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := GP78.row5_78
theorem row5_27 : sieve roster 3 [(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := GP27.row5_27
theorem row5_115 : sieve roster 3 [(10,10,20),(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := GP115.row5_115
#print axioms row5_115
end MF25.ChapterSix.Table56
end
