import SevenNormThenRingPilot

-- SevenDirectConeNNVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeNNRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[0]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (0:ℕ) := by
  change v 324 = _
  have h324 := hg 324 (.mul 74 322) (by decide +kernel)
  have h322 := hg 322 (.mul 16 16) (by decide +kernel)
  simp only [graphOpReal] at h324 h322
  simp only [h324,h322]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[1]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitNN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeNNRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[2]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (2:ℕ) := by
  change v 349 = _
  have h349 := hg 349 (.add 328 329) (by decide +kernel)
  have h329 := hg 329 (.add 323 328) (by decide +kernel)
  have h328 := hg 328 (.mul 74 326) (by decide +kernel)
  have h326 := hg 326 (.mul 16 108) (by decide +kernel)
  have h323 := hg 323 (.mul 73 322) (by decide +kernel)
  have h322 := hg 322 (.mul 16 16) (by decide +kernel)
  simp only [graphOpReal] at h349 h329 h328 h326 h323 h322
  simp only [h349,h329,h328,h326,h323,h322]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[3]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (3:ℕ) := by
  change v 337 = _
  have h337 := hg 337 (.add 325 325) (by decide +kernel)
  have h325 := hg 325 (.mul 15 16) (by decide +kernel)
  simp only [graphOpReal] at h337 h325
  simp only [h337,h325]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[4]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (4:ℕ) := by
  change v 377 = _
  have h377 := hg 377 (.add 333 355) (by decide +kernel)
  have h355 := hg 355 (.add 348 354) (by decide +kernel)
  have h354 := hg 354 (.mul 74 351) (by decide +kernel)
  have h351 := hg 351 (.mul 108 108) (by decide +kernel)
  have h348 := hg 348 (.add 327 339) (by decide +kernel)
  have h339 := hg 339 (.add 334 338) (by decide +kernel)
  have h338 := hg 338 (.mul 15 15) (by decide +kernel)
  have h334 := hg 334 (.add 327 333) (by decide +kernel)
  have h333 := hg 333 (.mul 74 331) (by decide +kernel)
  have h331 := hg 331 (.mul 16 109) (by decide +kernel)
  have h327 := hg 327 (.mul 73 326) (by decide +kernel)
  have h326 := hg 326 (.mul 16 108) (by decide +kernel)
  simp only [graphOpReal] at h377 h355 h354 h351 h348 h339 h338 h334 h333 h331 h327 h326
  simp only [h377,h355,h354,h351,h348,h339,h338,h334,h333,h331,h327,h326]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[5]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (5:ℕ) := by
  change v 366 = _
  have h366 := hg 366 (.add 330 350) (by decide +kernel)
  have h350 := hg 350 (.add 340 341) (by decide +kernel)
  have h341 := hg 341 (.add 330 340) (by decide +kernel)
  have h340 := hg 340 (.mul 15 108) (by decide +kernel)
  have h330 := hg 330 (.mul 14 16) (by decide +kernel)
  simp only [graphOpReal] at h366 h350 h341 h340 h330
  simp only [h366,h350,h341,h340,h330]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[6]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (6:ℕ) := by
  change v 380 = _
  have h380 := hg 380 (.add 361 376) (by decide +kernel)
  have h376 := hg 376 (.add 332 367) (by decide +kernel)
  have h367 := hg 367 (.add 342 362) (by decide +kernel)
  have h362 := hg 362 (.add 353 361) (by decide +kernel)
  have h361 := hg 361 (.mul 74 358) (by decide +kernel)
  have h358 := hg 358 (.mul 108 109) (by decide +kernel)
  have h353 := hg 353 (.add 343 352) (by decide +kernel)
  have h352 := hg 352 (.mul 73 351) (by decide +kernel)
  have h351 := hg 351 (.mul 108 108) (by decide +kernel)
  have h343 := hg 343 (.add 332 342) (by decide +kernel)
  have h342 := hg 342 (.mul 14 15) (by decide +kernel)
  have h332 := hg 332 (.mul 73 331) (by decide +kernel)
  have h331 := hg 331 (.mul 16 109) (by decide +kernel)
  simp only [graphOpReal] at h380 h376 h367 h362 h361 h358 h353 h352 h351 h343 h342 h332 h331
  simp only [h380,h376,h367,h362,h361,h358,h353,h352,h351,h343,h342,h332,h331]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[7]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (7:ℕ) := by
  change v 390 = _
  have h390 := hg 390 (.add 335 378) (by decide +kernel)
  have h378 := hg 378 (.add 344 368) (by decide +kernel)
  have h368 := hg 368 (.add 356 357) (by decide +kernel)
  have h357 := hg 357 (.add 345 356) (by decide +kernel)
  have h356 := hg 356 (.mul 14 108) (by decide +kernel)
  have h345 := hg 345 (.add 335 344) (by decide +kernel)
  have h344 := hg 344 (.mul 15 109) (by decide +kernel)
  have h335 := hg 335 (.mul 16 110) (by decide +kernel)
  simp only [graphOpReal] at h390 h378 h368 h357 h356 h345 h344 h335
  simp only [h390,h378,h368,h357,h356,h345,h344,h335]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[8]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (8:ℕ) := by
  change v 391 = _
  have h391 := hg 391 (.add 346 386) (by decide +kernel)
  have h386 := hg 386 (.add 379 385) (by decide +kernel)
  have h385 := hg 385 (.mul 74 382) (by decide +kernel)
  have h382 := hg 382 (.mul 109 109) (by decide +kernel)
  have h379 := hg 379 (.add 359 370) (by decide +kernel)
  have h370 := hg 370 (.add 360 369) (by decide +kernel)
  have h369 := hg 369 (.mul 14 14) (by decide +kernel)
  have h360 := hg 360 (.add 346 359) (by decide +kernel)
  have h359 := hg 359 (.mul 73 358) (by decide +kernel)
  have h358 := hg 358 (.mul 108 109) (by decide +kernel)
  have h346 := hg 346 (.mul 15 110) (by decide +kernel)
  simp only [graphOpReal] at h391 h386 h385 h382 h379 h370 h369 h360 h359 h358 h346
  simp only [h391,h386,h385,h382,h379,h370,h369,h360,h359,h358,h346]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[9]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (9:ℕ) := by
  change v 398 = _
  have h398 := hg 398 (.add 336 392) (by decide +kernel)
  have h392 := hg 392 (.add 363 381) (by decide +kernel)
  have h381 := hg 381 (.add 371 372) (by decide +kernel)
  have h372 := hg 372 (.add 364 371) (by decide +kernel)
  have h371 := hg 371 (.mul 14 109) (by decide +kernel)
  have h364 := hg 364 (.add 336 363) (by decide +kernel)
  have h363 := hg 363 (.mul 108 110) (by decide +kernel)
  have h336 := hg 336 (.mul 13 16) (by decide +kernel)
  simp only [graphOpReal] at h398 h392 h381 h372 h371 h364 h363 h336
  simp only [h398,h392,h381,h372,h371,h364,h363,h336]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[10]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (10:ℕ) := by
  change v 399 = _
  have h399 := hg 399 (.add 347 393) (by decide +kernel)
  have h393 := hg 393 (.add 373 384) (by decide +kernel)
  have h384 := hg 384 (.add 374 383) (by decide +kernel)
  have h383 := hg 383 (.mul 73 382) (by decide +kernel)
  have h382 := hg 382 (.mul 109 109) (by decide +kernel)
  have h374 := hg 374 (.add 347 373) (by decide +kernel)
  have h373 := hg 373 (.mul 14 110) (by decide +kernel)
  have h347 := hg 347 (.mul 13 15) (by decide +kernel)
  simp only [graphOpReal] at h399 h393 h384 h383 h382 h374 h373 h347
  simp only [h399,h393,h384,h383,h382,h374,h373,h347]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[11]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (11:ℕ) := by
  change v 400 = _
  have h400 := hg 400 (.add 365 394) (by decide +kernel)
  have h394 := hg 394 (.add 387 388) (by decide +kernel)
  have h388 := hg 388 (.add 365 387) (by decide +kernel)
  have h387 := hg 387 (.mul 109 110) (by decide +kernel)
  have h365 := hg 365 (.mul 13 108) (by decide +kernel)
  simp only [graphOpReal] at h400 h394 h388 h387 h365
  simp only [h400,h394,h388,h387,h365]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[12]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (12:ℕ) := by
  change v 401 = _
  have h401 := hg 401 (.add 375 396) (by decide +kernel)
  have h396 := hg 396 (.add 375 395) (by decide +kernel)
  have h395 := hg 395 (.mul 110 110) (by decide +kernel)
  have h375 := hg 375 (.mul 13 14) (by decide +kernel)
  simp only [graphOpReal] at h401 h396 h395 h375
  simp only [h401,h396,h395,h375]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[13]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (13:ℕ) := by
  change v 402 = _
  have h402 := hg 402 (.add 389 389) (by decide +kernel)
  have h389 := hg 389 (.mul 13 109) (by decide +kernel)
  simp only [graphOpReal] at h402 h389
  simp only [h402,h389]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[14]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (14:ℕ) := by
  change v 403 = _
  have h403 := hg 403 (.add 397 397) (by decide +kernel)
  have h397 := hg 397 (.mul 13 110) (by decide +kernel)
  simp only [graphOpReal] at h403 h397
  simp only [h403,h397]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[15]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (15:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitNN,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeNNRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitNN[16]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) (16:ℕ) := by
  change v 404 = _
  have h404 := hg 404 (.mul 13 13) (by decide +kernel)
  simp only [graphOpReal] at h404
  simp only [h404]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitN,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeNNActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=17) sevenConeLitNN v =
      (fun i : Fin 17 => convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitN v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeNNRow00 x v hg
  · exact sevenConeNNRow01 x v hg
  · exact sevenConeNNRow02 x v hg
  · exact sevenConeNNRow03 x v hg
  · exact sevenConeNNRow04 x v hg
  · exact sevenConeNNRow05 x v hg
  · exact sevenConeNNRow06 x v hg
  · exact sevenConeNNRow07 x v hg
  · exact sevenConeNNRow08 x v hg
  · exact sevenConeNNRow09 x v hg
  · exact sevenConeNNRow10 x v hg
  · exact sevenConeNNRow11 x v hg
  · exact sevenConeNNRow12 x v hg
  · exact sevenConeNNRow13 x v hg
  · exact sevenConeNNRow14 x v hg
  · exact sevenConeNNRow15 x v hg
  · exact sevenConeNNRow16 x v hg

#print axioms sevenConeNNActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeRRVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeRRRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[0]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (0:ℕ) := by
  change v 407 = _
  have h407 := hg 407 (.mul 74 405) (by decide +kernel)
  have h405 := hg 405 (.mul 12 12) (by decide +kernel)
  simp only [graphOpReal] at h407 h405
  simp only [h407,h405]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[1]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitRR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeRRRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[2]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (2:ℕ) := by
  change v 430 = _
  have h430 := hg 430 (.add 411 412) (by decide +kernel)
  have h412 := hg 412 (.add 406 411) (by decide +kernel)
  have h411 := hg 411 (.mul 74 409) (by decide +kernel)
  have h409 := hg 409 (.mul 12 89) (by decide +kernel)
  have h406 := hg 406 (.mul 73 405) (by decide +kernel)
  have h405 := hg 405 (.mul 12 12) (by decide +kernel)
  simp only [graphOpReal] at h430 h412 h411 h409 h406 h405
  simp only [h430,h412,h411,h409,h406,h405]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[3]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (3:ℕ) := by
  change v 419 = _
  have h419 := hg 419 (.add 408 408) (by decide +kernel)
  have h408 := hg 408 (.mul 11 12) (by decide +kernel)
  simp only [graphOpReal] at h419 h408
  simp only [h419,h408]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[4]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (4:ℕ) := by
  change v 456 = _
  have h456 := hg 456 (.add 416 436) (by decide +kernel)
  have h436 := hg 436 (.add 429 435) (by decide +kernel)
  have h435 := hg 435 (.mul 74 432) (by decide +kernel)
  have h432 := hg 432 (.mul 89 89) (by decide +kernel)
  have h429 := hg 429 (.add 410 421) (by decide +kernel)
  have h421 := hg 421 (.add 417 420) (by decide +kernel)
  have h420 := hg 420 (.mul 11 11) (by decide +kernel)
  have h417 := hg 417 (.add 410 416) (by decide +kernel)
  have h416 := hg 416 (.mul 74 414) (by decide +kernel)
  have h414 := hg 414 (.mul 4 12) (by decide +kernel)
  have h410 := hg 410 (.mul 73 409) (by decide +kernel)
  have h409 := hg 409 (.mul 12 89) (by decide +kernel)
  simp only [graphOpReal] at h456 h436 h435 h432 h429 h421 h420 h417 h416 h414 h410 h409
  simp only [h456,h436,h435,h432,h429,h421,h420,h417,h416,h414,h410,h409]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[5]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (5:ℕ) := by
  change v 446 = _
  have h446 := hg 446 (.add 413 431) (by decide +kernel)
  have h431 := hg 431 (.add 422 423) (by decide +kernel)
  have h423 := hg 423 (.add 413 422) (by decide +kernel)
  have h422 := hg 422 (.mul 11 89) (by decide +kernel)
  have h413 := hg 413 (.mul 10 12) (by decide +kernel)
  simp only [graphOpReal] at h446 h431 h423 h422 h413
  simp only [h446,h431,h423,h422,h413]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[6]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (6:ℕ) := by
  change v 459 = _
  have h459 := hg 459 (.add 442 455) (by decide +kernel)
  have h455 := hg 455 (.add 415 447) (by decide +kernel)
  have h447 := hg 447 (.add 424 443) (by decide +kernel)
  have h443 := hg 443 (.add 434 442) (by decide +kernel)
  have h442 := hg 442 (.mul 74 439) (by decide +kernel)
  have h439 := hg 439 (.mul 4 89) (by decide +kernel)
  have h434 := hg 434 (.add 425 433) (by decide +kernel)
  have h433 := hg 433 (.mul 73 432) (by decide +kernel)
  have h432 := hg 432 (.mul 89 89) (by decide +kernel)
  have h425 := hg 425 (.add 415 424) (by decide +kernel)
  have h424 := hg 424 (.mul 10 11) (by decide +kernel)
  have h415 := hg 415 (.mul 73 414) (by decide +kernel)
  have h414 := hg 414 (.mul 4 12) (by decide +kernel)
  simp only [graphOpReal] at h459 h455 h447 h443 h442 h439 h434 h433 h432 h425 h424 h415 h414
  simp only [h459,h455,h447,h443,h442,h439,h434,h433,h432,h425,h424,h415,h414]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[7]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (7:ℕ) := by
  change v 468 = _
  have h468 := hg 468 (.add 418 457) (by decide +kernel)
  have h457 := hg 457 (.add 426 448) (by decide +kernel)
  have h448 := hg 448 (.add 437 438) (by decide +kernel)
  have h438 := hg 438 (.add 427 437) (by decide +kernel)
  have h437 := hg 437 (.mul 10 89) (by decide +kernel)
  have h427 := hg 427 (.add 418 426) (by decide +kernel)
  have h426 := hg 426 (.mul 4 11) (by decide +kernel)
  have h418 := hg 418 (.mul 0 12) (by decide +kernel)
  simp only [graphOpReal] at h468 h457 h448 h438 h437 h427 h426 h418
  simp only [h468,h457,h448,h438,h437,h427,h426,h418]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[8]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (8:ℕ) := by
  change v 469 = _
  have h469 := hg 469 (.add 428 465) (by decide +kernel)
  have h465 := hg 465 (.add 458 464) (by decide +kernel)
  have h464 := hg 464 (.mul 74 461) (by decide +kernel)
  have h461 := hg 461 (.mul 4 4) (by decide +kernel)
  have h458 := hg 458 (.add 440 450) (by decide +kernel)
  have h450 := hg 450 (.add 441 449) (by decide +kernel)
  have h449 := hg 449 (.mul 10 10) (by decide +kernel)
  have h441 := hg 441 (.add 428 440) (by decide +kernel)
  have h440 := hg 440 (.mul 73 439) (by decide +kernel)
  have h439 := hg 439 (.mul 4 89) (by decide +kernel)
  have h428 := hg 428 (.mul 0 11) (by decide +kernel)
  simp only [graphOpReal] at h469 h465 h464 h461 h458 h450 h449 h441 h440 h439 h428
  simp only [h469,h465,h464,h461,h458,h450,h449,h441,h440,h439,h428]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[9]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (9:ℕ) := by
  change v 475 = _
  have h475 := hg 475 (.add 12 470) (by decide +kernel)
  have h470 := hg 470 (.add 444 460) (by decide +kernel)
  have h460 := hg 460 (.add 451 452) (by decide +kernel)
  have h452 := hg 452 (.add 445 451) (by decide +kernel)
  have h451 := hg 451 (.mul 4 10) (by decide +kernel)
  have h445 := hg 445 (.add 12 444) (by decide +kernel)
  have h444 := hg 444 (.mul 0 89) (by decide +kernel)
  simp only [graphOpReal] at h475 h470 h460 h452 h451 h445 h444
  simp only [h475,h470,h460,h452,h451,h445,h444]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[10]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (10:ℕ) := by
  change v 476 = _
  have h476 := hg 476 (.add 11 471) (by decide +kernel)
  have h471 := hg 471 (.add 453 463) (by decide +kernel)
  have h463 := hg 463 (.add 454 462) (by decide +kernel)
  have h462 := hg 462 (.mul 73 461) (by decide +kernel)
  have h461 := hg 461 (.mul 4 4) (by decide +kernel)
  have h454 := hg 454 (.add 11 453) (by decide +kernel)
  have h453 := hg 453 (.mul 0 10) (by decide +kernel)
  simp only [graphOpReal] at h476 h471 h463 h462 h461 h454 h453
  simp only [h476,h471,h463,h462,h461,h454,h453]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[11]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (11:ℕ) := by
  change v 477 = _
  have h477 := hg 477 (.add 89 472) (by decide +kernel)
  have h472 := hg 472 (.add 466 467) (by decide +kernel)
  have h467 := hg 467 (.add 89 466) (by decide +kernel)
  have h466 := hg 466 (.mul 0 4) (by decide +kernel)
  simp only [graphOpReal] at h477 h472 h467 h466
  simp only [h477,h472,h467,h466]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[12]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (12:ℕ) := by
  change v 478 = _
  have h478 := hg 478 (.add 10 474) (by decide +kernel)
  have h474 := hg 474 (.add 10 473) (by decide +kernel)
  have h473 := hg 473 (.mul 0 0) (by decide +kernel)
  simp only [graphOpReal] at h478 h474 h473
  simp only [h478,h474,h473]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[13]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (13:ℕ) := by
  change v 479 = _
  have h479 := hg 479 (.add 4 4) (by decide +kernel)
  simp only [graphOpReal] at h479
  simp only [h479]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[14]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (14:ℕ) := by
  change v 480 = _
  have h480 := hg 480 (.add 0 0) (by decide +kernel)
  simp only [graphOpReal] at h480
  simp only [h480]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeRRRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[15]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (15:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitRR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeRRRow16 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitRR[16]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) (16:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitRR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeRRActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=17) sevenConeLitRR v =
      (fun i : Fin 17 => convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitR v) (sevenLiteralVec (n:=9) sevenConeLitR v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeRRRow00 x v hg
  · exact sevenConeRRRow01 x v hg
  · exact sevenConeRRRow02 x v hg
  · exact sevenConeRRRow03 x v hg
  · exact sevenConeRRRow04 x v hg
  · exact sevenConeRRRow05 x v hg
  · exact sevenConeRRRow06 x v hg
  · exact sevenConeRRRow07 x v hg
  · exact sevenConeRRRow08 x v hg
  · exact sevenConeRRRow09 x v hg
  · exact sevenConeRRRow10 x v hg
  · exact sevenConeRRRow11 x v hg
  · exact sevenConeRRRow12 x v hg
  · exact sevenConeRRRow13 x v hg
  · exact sevenConeRRRow14 x v hg
  · exact sevenConeRRRow15 x v hg
  · exact sevenConeRRRow16 x v hg

#print axioms sevenConeRRActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeKKVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeKKRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[0]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (0:ℕ) := by
  change v 483 = _
  have h483 := hg 483 (.mul 74 481) (by decide +kernel)
  have h481 := hg 481 (.mul 20 20) (by decide +kernel)
  simp only [graphOpReal] at h483 h481
  simp only [h483,h481]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[1]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitKK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeKKRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[2]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (2:ℕ) := by
  change v 508 = _
  have h508 := hg 508 (.add 487 488) (by decide +kernel)
  have h488 := hg 488 (.add 482 487) (by decide +kernel)
  have h487 := hg 487 (.mul 74 485) (by decide +kernel)
  have h485 := hg 485 (.mul 20 111) (by decide +kernel)
  have h482 := hg 482 (.mul 73 481) (by decide +kernel)
  have h481 := hg 481 (.mul 20 20) (by decide +kernel)
  simp only [graphOpReal] at h508 h488 h487 h485 h482 h481
  simp only [h508,h488,h487,h485,h482,h481]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[3]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (3:ℕ) := by
  change v 496 = _
  have h496 := hg 496 (.add 484 484) (by decide +kernel)
  have h484 := hg 484 (.mul 19 20) (by decide +kernel)
  simp only [graphOpReal] at h496 h484
  simp only [h496,h484]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[4]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (4:ℕ) := by
  change v 536 = _
  have h536 := hg 536 (.add 492 514) (by decide +kernel)
  have h514 := hg 514 (.add 507 513) (by decide +kernel)
  have h513 := hg 513 (.mul 74 510) (by decide +kernel)
  have h510 := hg 510 (.mul 111 111) (by decide +kernel)
  have h507 := hg 507 (.add 486 498) (by decide +kernel)
  have h498 := hg 498 (.add 493 497) (by decide +kernel)
  have h497 := hg 497 (.mul 19 19) (by decide +kernel)
  have h493 := hg 493 (.add 486 492) (by decide +kernel)
  have h492 := hg 492 (.mul 74 490) (by decide +kernel)
  have h490 := hg 490 (.mul 20 112) (by decide +kernel)
  have h486 := hg 486 (.mul 73 485) (by decide +kernel)
  have h485 := hg 485 (.mul 20 111) (by decide +kernel)
  simp only [graphOpReal] at h536 h514 h513 h510 h507 h498 h497 h493 h492 h490 h486 h485
  simp only [h536,h514,h513,h510,h507,h498,h497,h493,h492,h490,h486,h485]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[5]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (5:ℕ) := by
  change v 525 = _
  have h525 := hg 525 (.add 489 509) (by decide +kernel)
  have h509 := hg 509 (.add 499 500) (by decide +kernel)
  have h500 := hg 500 (.add 489 499) (by decide +kernel)
  have h499 := hg 499 (.mul 19 111) (by decide +kernel)
  have h489 := hg 489 (.mul 18 20) (by decide +kernel)
  simp only [graphOpReal] at h525 h509 h500 h499 h489
  simp only [h525,h509,h500,h499,h489]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[6]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (6:ℕ) := by
  change v 539 = _
  have h539 := hg 539 (.add 520 535) (by decide +kernel)
  have h535 := hg 535 (.add 491 526) (by decide +kernel)
  have h526 := hg 526 (.add 501 521) (by decide +kernel)
  have h521 := hg 521 (.add 512 520) (by decide +kernel)
  have h520 := hg 520 (.mul 74 517) (by decide +kernel)
  have h517 := hg 517 (.mul 111 112) (by decide +kernel)
  have h512 := hg 512 (.add 502 511) (by decide +kernel)
  have h511 := hg 511 (.mul 73 510) (by decide +kernel)
  have h510 := hg 510 (.mul 111 111) (by decide +kernel)
  have h502 := hg 502 (.add 491 501) (by decide +kernel)
  have h501 := hg 501 (.mul 18 19) (by decide +kernel)
  have h491 := hg 491 (.mul 73 490) (by decide +kernel)
  have h490 := hg 490 (.mul 20 112) (by decide +kernel)
  simp only [graphOpReal] at h539 h535 h526 h521 h520 h517 h512 h511 h510 h502 h501 h491 h490
  simp only [h539,h535,h526,h521,h520,h517,h512,h511,h510,h502,h501,h491,h490]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[7]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (7:ℕ) := by
  change v 549 = _
  have h549 := hg 549 (.add 494 537) (by decide +kernel)
  have h537 := hg 537 (.add 503 527) (by decide +kernel)
  have h527 := hg 527 (.add 515 516) (by decide +kernel)
  have h516 := hg 516 (.add 504 515) (by decide +kernel)
  have h515 := hg 515 (.mul 18 111) (by decide +kernel)
  have h504 := hg 504 (.add 494 503) (by decide +kernel)
  have h503 := hg 503 (.mul 19 112) (by decide +kernel)
  have h494 := hg 494 (.mul 20 113) (by decide +kernel)
  simp only [graphOpReal] at h549 h537 h527 h516 h515 h504 h503 h494
  simp only [h549,h537,h527,h516,h515,h504,h503,h494]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[8]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (8:ℕ) := by
  change v 550 = _
  have h550 := hg 550 (.add 505 545) (by decide +kernel)
  have h545 := hg 545 (.add 538 544) (by decide +kernel)
  have h544 := hg 544 (.mul 74 541) (by decide +kernel)
  have h541 := hg 541 (.mul 112 112) (by decide +kernel)
  have h538 := hg 538 (.add 518 529) (by decide +kernel)
  have h529 := hg 529 (.add 519 528) (by decide +kernel)
  have h528 := hg 528 (.mul 18 18) (by decide +kernel)
  have h519 := hg 519 (.add 505 518) (by decide +kernel)
  have h518 := hg 518 (.mul 73 517) (by decide +kernel)
  have h517 := hg 517 (.mul 111 112) (by decide +kernel)
  have h505 := hg 505 (.mul 19 113) (by decide +kernel)
  simp only [graphOpReal] at h550 h545 h544 h541 h538 h529 h528 h519 h518 h517 h505
  simp only [h550,h545,h544,h541,h538,h529,h528,h519,h518,h517,h505]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[9]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (9:ℕ) := by
  change v 557 = _
  have h557 := hg 557 (.add 495 551) (by decide +kernel)
  have h551 := hg 551 (.add 522 540) (by decide +kernel)
  have h540 := hg 540 (.add 530 531) (by decide +kernel)
  have h531 := hg 531 (.add 523 530) (by decide +kernel)
  have h530 := hg 530 (.mul 18 112) (by decide +kernel)
  have h523 := hg 523 (.add 495 522) (by decide +kernel)
  have h522 := hg 522 (.mul 111 113) (by decide +kernel)
  have h495 := hg 495 (.mul 17 20) (by decide +kernel)
  simp only [graphOpReal] at h557 h551 h540 h531 h530 h523 h522 h495
  simp only [h557,h551,h540,h531,h530,h523,h522,h495]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[10]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (10:ℕ) := by
  change v 558 = _
  have h558 := hg 558 (.add 506 552) (by decide +kernel)
  have h552 := hg 552 (.add 532 543) (by decide +kernel)
  have h543 := hg 543 (.add 533 542) (by decide +kernel)
  have h542 := hg 542 (.mul 73 541) (by decide +kernel)
  have h541 := hg 541 (.mul 112 112) (by decide +kernel)
  have h533 := hg 533 (.add 506 532) (by decide +kernel)
  have h532 := hg 532 (.mul 18 113) (by decide +kernel)
  have h506 := hg 506 (.mul 17 19) (by decide +kernel)
  simp only [graphOpReal] at h558 h552 h543 h542 h541 h533 h532 h506
  simp only [h558,h552,h543,h542,h541,h533,h532,h506]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[11]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (11:ℕ) := by
  change v 559 = _
  have h559 := hg 559 (.add 524 553) (by decide +kernel)
  have h553 := hg 553 (.add 546 547) (by decide +kernel)
  have h547 := hg 547 (.add 524 546) (by decide +kernel)
  have h546 := hg 546 (.mul 112 113) (by decide +kernel)
  have h524 := hg 524 (.mul 17 111) (by decide +kernel)
  simp only [graphOpReal] at h559 h553 h547 h546 h524
  simp only [h559,h553,h547,h546,h524]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[12]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (12:ℕ) := by
  change v 560 = _
  have h560 := hg 560 (.add 534 555) (by decide +kernel)
  have h555 := hg 555 (.add 534 554) (by decide +kernel)
  have h554 := hg 554 (.mul 113 113) (by decide +kernel)
  have h534 := hg 534 (.mul 17 18) (by decide +kernel)
  simp only [graphOpReal] at h560 h555 h554 h534
  simp only [h560,h555,h554,h534]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[13]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (13:ℕ) := by
  change v 561 = _
  have h561 := hg 561 (.add 548 548) (by decide +kernel)
  have h548 := hg 548 (.mul 17 112) (by decide +kernel)
  simp only [graphOpReal] at h561 h548
  simp only [h561,h548]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[14]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (14:ℕ) := by
  change v 562 = _
  have h562 := hg 562 (.add 556 556) (by decide +kernel)
  have h556 := hg 556 (.mul 17 113) (by decide +kernel)
  simp only [graphOpReal] at h562 h556
  simp only [h562,h556]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[15]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (15:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitKK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeKKRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitKK[16]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) (16:ℕ) := by
  change v 563 = _
  have h563 := hg 563 (.mul 17 17) (by decide +kernel)
  simp only [graphOpReal] at h563
  simp only [h563]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeKKActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=17) sevenConeLitKK v =
      (fun i : Fin 17 => convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitK v) (sevenLiteralVec (n:=9) sevenConeLitK v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeKKRow00 x v hg
  · exact sevenConeKKRow01 x v hg
  · exact sevenConeKKRow02 x v hg
  · exact sevenConeKKRow03 x v hg
  · exact sevenConeKKRow04 x v hg
  · exact sevenConeKKRow05 x v hg
  · exact sevenConeKKRow06 x v hg
  · exact sevenConeKKRow07 x v hg
  · exact sevenConeKKRow08 x v hg
  · exact sevenConeKKRow09 x v hg
  · exact sevenConeKKRow10 x v hg
  · exact sevenConeKKRow11 x v hg
  · exact sevenConeKKRow12 x v hg
  · exact sevenConeKKRow13 x v hg
  · exact sevenConeKKRow14 x v hg
  · exact sevenConeKKRow15 x v hg
  · exact sevenConeKKRow16 x v hg

#print axioms sevenConeKKActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeAVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeARow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[0]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (0:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (0:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (0:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (0:ℕ)) := by
  change v 625 = _
  have h625 := hg 625 (.add 595 624) (by decide +kernel)
  have h624 := hg 624 (.mul 21 565) (by decide +kernel)
  have h595 := hg 595 (.add 116 594) (by decide +kernel)
  have h594 := hg 594 (.mul 75 324) (by decide +kernel)
  have h565 := hg 565 (.add 407 564) (by decide +kernel)
  have h564 := hg 564 (.mul 75 483) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h625 h624 h595 h594 h565 h564 h75
  simp only [h625,h624,h595,h594,h565,h564,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[1]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (1:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (1:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (1:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (1:ℕ)) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad,sevenConeLitA,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeARow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[2]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (2:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (2:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (2:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (2:ℕ)) := by
  change v 627 = _
  have h627 := hg 627 (.add 597 626) (by decide +kernel)
  have h626 := hg 626 (.mul 21 567) (by decide +kernel)
  have h597 := hg 597 (.add 157 596) (by decide +kernel)
  have h596 := hg 596 (.mul 75 349) (by decide +kernel)
  have h567 := hg 567 (.add 430 566) (by decide +kernel)
  have h566 := hg 566 (.mul 75 508) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h627 h626 h597 h596 h567 h566 h75
  simp only [h627,h626,h597,h596,h567,h566,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[3]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (3:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (3:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (3:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (3:ℕ)) := by
  change v 629 = _
  have h629 := hg 629 (.add 599 628) (by decide +kernel)
  have h628 := hg 628 (.mul 21 569) (by decide +kernel)
  have h599 := hg 599 (.add 138 598) (by decide +kernel)
  have h598 := hg 598 (.mul 75 337) (by decide +kernel)
  have h569 := hg 569 (.add 419 568) (by decide +kernel)
  have h568 := hg 568 (.mul 75 496) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h629 h628 h599 h598 h569 h568 h75
  simp only [h629,h628,h599,h598,h569,h568,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[4]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (4:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (4:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (4:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (4:ℕ)) := by
  change v 631 = _
  have h631 := hg 631 (.add 601 630) (by decide +kernel)
  have h630 := hg 630 (.mul 21 571) (by decide +kernel)
  have h601 := hg 601 (.add 205 600) (by decide +kernel)
  have h600 := hg 600 (.mul 75 377) (by decide +kernel)
  have h571 := hg 571 (.add 456 570) (by decide +kernel)
  have h570 := hg 570 (.mul 75 536) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h631 h630 h601 h600 h571 h570 h75
  simp only [h631,h630,h601,h600,h571,h570,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[5]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (5:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (5:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (5:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (5:ℕ)) := by
  change v 633 = _
  have h633 := hg 633 (.add 603 632) (by decide +kernel)
  have h632 := hg 632 (.mul 21 573) (by decide +kernel)
  have h603 := hg 603 (.add 187 602) (by decide +kernel)
  have h602 := hg 602 (.mul 75 366) (by decide +kernel)
  have h573 := hg 573 (.add 446 572) (by decide +kernel)
  have h572 := hg 572 (.mul 75 525) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h633 h632 h603 h602 h573 h572 h75
  simp only [h633,h632,h603,h602,h573,h572,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[6]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (6:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (6:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (6:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (6:ℕ)) := by
  change v 635 = _
  have h635 := hg 635 (.add 605 634) (by decide +kernel)
  have h634 := hg 634 (.mul 21 575) (by decide +kernel)
  have h605 := hg 605 (.add 247 604) (by decide +kernel)
  have h604 := hg 604 (.mul 75 380) (by decide +kernel)
  have h575 := hg 575 (.add 459 574) (by decide +kernel)
  have h574 := hg 574 (.mul 75 539) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h635 h634 h605 h604 h575 h574 h75
  simp only [h635,h634,h605,h604,h575,h574,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[7]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (7:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (7:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (7:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (7:ℕ)) := by
  change v 637 = _
  have h637 := hg 637 (.add 607 636) (by decide +kernel)
  have h636 := hg 636 (.mul 21 577) (by decide +kernel)
  have h607 := hg 607 (.add 231 606) (by decide +kernel)
  have h606 := hg 606 (.mul 75 390) (by decide +kernel)
  have h577 := hg 577 (.add 468 576) (by decide +kernel)
  have h576 := hg 576 (.mul 75 549) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h637 h636 h607 h606 h577 h576 h75
  simp only [h637,h636,h607,h606,h577,h576,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[8]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (8:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (8:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (8:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (8:ℕ)) := by
  change v 639 = _
  have h639 := hg 639 (.add 609 638) (by decide +kernel)
  have h638 := hg 638 (.mul 21 579) (by decide +kernel)
  have h609 := hg 609 (.add 283 608) (by decide +kernel)
  have h608 := hg 608 (.mul 75 391) (by decide +kernel)
  have h579 := hg 579 (.add 469 578) (by decide +kernel)
  have h578 := hg 578 (.mul 75 550) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h639 h638 h609 h608 h579 h578 h75
  simp only [h639,h638,h609,h608,h579,h578,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[9]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (9:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (9:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (9:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (9:ℕ)) := by
  change v 641 = _
  have h641 := hg 641 (.add 611 640) (by decide +kernel)
  have h640 := hg 640 (.mul 21 581) (by decide +kernel)
  have h611 := hg 611 (.add 269 610) (by decide +kernel)
  have h610 := hg 610 (.mul 75 398) (by decide +kernel)
  have h581 := hg 581 (.add 475 580) (by decide +kernel)
  have h580 := hg 580 (.mul 75 557) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h641 h640 h611 h610 h581 h580 h75
  simp only [h641,h640,h611,h610,h581,h580,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[10]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (10:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (10:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (10:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (10:ℕ)) := by
  change v 643 = _
  have h643 := hg 643 (.add 613 642) (by decide +kernel)
  have h642 := hg 642 (.mul 21 583) (by decide +kernel)
  have h613 := hg 613 (.add 286 612) (by decide +kernel)
  have h612 := hg 612 (.mul 75 399) (by decide +kernel)
  have h583 := hg 583 (.add 476 582) (by decide +kernel)
  have h582 := hg 582 (.mul 75 558) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h643 h642 h613 h612 h583 h582 h75
  simp only [h643,h642,h613,h612,h583,h582,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[11]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (11:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (11:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (11:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (11:ℕ)) := by
  change v 645 = _
  have h645 := hg 645 (.add 615 644) (by decide +kernel)
  have h644 := hg 644 (.mul 21 585) (by decide +kernel)
  have h615 := hg 615 (.add 301 614) (by decide +kernel)
  have h614 := hg 614 (.mul 75 400) (by decide +kernel)
  have h585 := hg 585 (.add 477 584) (by decide +kernel)
  have h584 := hg 584 (.mul 75 559) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h645 h644 h615 h614 h585 h584 h75
  simp only [h645,h644,h615,h614,h585,h584,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[12]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (12:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (12:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (12:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (12:ℕ)) := by
  change v 647 = _
  have h647 := hg 647 (.add 617 646) (by decide +kernel)
  have h646 := hg 646 (.mul 21 587) (by decide +kernel)
  have h617 := hg 617 (.add 302 616) (by decide +kernel)
  have h616 := hg 616 (.mul 75 401) (by decide +kernel)
  have h587 := hg 587 (.add 478 586) (by decide +kernel)
  have h586 := hg 586 (.mul 75 560) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h647 h646 h617 h616 h587 h586 h75
  simp only [h647,h646,h617,h616,h587,h586,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[13]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (13:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (13:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (13:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (13:ℕ)) := by
  change v 649 = _
  have h649 := hg 649 (.add 619 648) (by decide +kernel)
  have h648 := hg 648 (.mul 21 589) (by decide +kernel)
  have h619 := hg 619 (.add 312 618) (by decide +kernel)
  have h618 := hg 618 (.mul 75 402) (by decide +kernel)
  have h589 := hg 589 (.add 479 588) (by decide +kernel)
  have h588 := hg 588 (.mul 75 561) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h649 h648 h619 h618 h589 h588 h75
  simp only [h649,h648,h619,h618,h589,h588,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[14]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (14:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (14:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (14:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (14:ℕ)) := by
  change v 651 = _
  have h651 := hg 651 (.add 621 650) (by decide +kernel)
  have h650 := hg 650 (.mul 21 591) (by decide +kernel)
  have h621 := hg 621 (.add 313 620) (by decide +kernel)
  have h620 := hg 620 (.mul 75 403) (by decide +kernel)
  have h591 := hg 591 (.add 480 590) (by decide +kernel)
  have h590 := hg 590 (.mul 75 562) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h651 h650 h621 h620 h591 h590 h75
  simp only [h651,h650,h621,h620,h591,h590,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[15]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (15:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (15:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (15:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (15:ℕ)) := by
  change v 314 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[16]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (16:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (16:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (16:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (16:ℕ)) := by
  change v 653 = _
  have h653 := hg 653 (.add 623 652) (by decide +kernel)
  have h652 := hg 652 (.mul 21 593) (by decide +kernel)
  have h623 := hg 623 (.add 315 622) (by decide +kernel)
  have h622 := hg 622 (.mul 75 404) (by decide +kernel)
  have h593 := hg 593 (.add 81 592) (by decide +kernel)
  have h592 := hg 592 (.mul 75 563) (by decide +kernel)
  have h81 := hg 81 (.const 1 1) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h653 h652 h623 h622 h593 h592 h81 h75
  simp only [h653,h652,h623,h622,h593,h592,h81,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow17 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[17]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (17:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (17:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (17:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (17:ℕ)) := by
  change v 316 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow18 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[18]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (18:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (18:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (18:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (18:ℕ)) := by
  change v 317 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[19]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (19:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (19:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (19:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (19:ℕ)) := by
  change v 318 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[20]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (20:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (20:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (20:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (20:ℕ)) := by
  change v 319 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow21 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[21]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (21:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (21:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (21:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (21:ℕ)) := by
  change v 320 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow22 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[22]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (22:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (22:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (22:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (22:ℕ)) := by
  change v 321 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad]

theorem sevenConeARow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[23]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (23:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (23:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (23:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (23:ℕ)) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad,sevenConeLitA,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeARow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitA[24]! v = zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) (24:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) (24:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) (24:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) (24:ℕ)) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitMM,sevenConeLitNN,sevenConeLitRR,sevenConeLitKK,zeroPad,sevenConeLitA,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeAActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=25) sevenConeLitA v =
      (fun i : Fin 25 => zeroPad (sevenLiteralVec (n:=25) sevenConeLitMM v) i.val - zeroPad (sevenLiteralVec (n:=17) sevenConeLitNN v) i.val + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenConeLitRR v) i.val - zeroPad (sevenLiteralVec (n:=17) sevenConeLitKK v) i.val)) := by
  funext i
  fin_cases i
  · exact sevenConeARow00 x v hg
  · exact sevenConeARow01 x v hg
  · exact sevenConeARow02 x v hg
  · exact sevenConeARow03 x v hg
  · exact sevenConeARow04 x v hg
  · exact sevenConeARow05 x v hg
  · exact sevenConeARow06 x v hg
  · exact sevenConeARow07 x v hg
  · exact sevenConeARow08 x v hg
  · exact sevenConeARow09 x v hg
  · exact sevenConeARow10 x v hg
  · exact sevenConeARow11 x v hg
  · exact sevenConeARow12 x v hg
  · exact sevenConeARow13 x v hg
  · exact sevenConeARow14 x v hg
  · exact sevenConeARow15 x v hg
  · exact sevenConeARow16 x v hg
  · exact sevenConeARow17 x v hg
  · exact sevenConeARow18 x v hg
  · exact sevenConeARow19 x v hg
  · exact sevenConeARow20 x v hg
  · exact sevenConeARow21 x v hg
  · exact sevenConeARow22 x v hg
  · exact sevenConeARow23 x v hg
  · exact sevenConeARow24 x v hg

#print axioms sevenConeAActualVec
end
end ChapterSixVolume
end
