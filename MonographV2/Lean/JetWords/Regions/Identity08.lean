import SevenNormThenRingPilot

-- SevenDirectCubeRRVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeRRRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[0]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (0:ℕ) := by
  change v 384 = _
  have h384 := hg 384 (.mul 37 383) (by decide +kernel)
  have h383 := hg 383 (.mul 12 12) (by decide +kernel)
  simp only [graphOpReal] at h384 h383
  simp only [h384,h383]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[1]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitRR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeRRRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[2]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (2:ℕ) := by
  change v 405 = _
  have h405 := hg 405 (.add 387 388) (by decide +kernel)
  have h388 := hg 388 (.add 383 387) (by decide +kernel)
  have h387 := hg 387 (.mul 37 386) (by decide +kernel)
  have h386 := hg 386 (.mul 12 88) (by decide +kernel)
  have h383 := hg 383 (.mul 12 12) (by decide +kernel)
  simp only [graphOpReal] at h405 h388 h387 h386 h383
  simp only [h405,h388,h387,h386,h383]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[3]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (3:ℕ) := by
  change v 394 = _
  have h394 := hg 394 (.add 385 385) (by decide +kernel)
  have h385 := hg 385 (.mul 11 12) (by decide +kernel)
  simp only [graphOpReal] at h394 h385
  simp only [h394,h385]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[4]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (4:ℕ) := by
  change v 429 = _
  have h429 := hg 429 (.add 391 410) (by decide +kernel)
  have h410 := hg 410 (.add 404 409) (by decide +kernel)
  have h409 := hg 409 (.mul 37 407) (by decide +kernel)
  have h407 := hg 407 (.mul 88 88) (by decide +kernel)
  have h404 := hg 404 (.add 386 396) (by decide +kernel)
  have h396 := hg 396 (.add 392 395) (by decide +kernel)
  have h395 := hg 395 (.mul 11 11) (by decide +kernel)
  have h392 := hg 392 (.add 386 391) (by decide +kernel)
  have h391 := hg 391 (.mul 37 390) (by decide +kernel)
  have h390 := hg 390 (.mul 4 12) (by decide +kernel)
  have h386 := hg 386 (.mul 12 88) (by decide +kernel)
  simp only [graphOpReal] at h429 h410 h409 h407 h404 h396 h395 h392 h391 h390 h386
  simp only [h429,h410,h409,h407,h404,h396,h395,h392,h391,h390,h386]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[5]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (5:ℕ) := by
  change v 419 = _
  have h419 := hg 419 (.add 389 406) (by decide +kernel)
  have h406 := hg 406 (.add 397 398) (by decide +kernel)
  have h398 := hg 398 (.add 389 397) (by decide +kernel)
  have h397 := hg 397 (.mul 11 88) (by decide +kernel)
  have h389 := hg 389 (.mul 10 12) (by decide +kernel)
  simp only [graphOpReal] at h419 h406 h398 h397 h389
  simp only [h419,h406,h398,h397,h389]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[6]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (6:ℕ) := by
  change v 432 = _
  have h432 := hg 432 (.add 415 428) (by decide +kernel)
  have h428 := hg 428 (.add 390 420) (by decide +kernel)
  have h420 := hg 420 (.add 399 416) (by decide +kernel)
  have h416 := hg 416 (.add 408 415) (by decide +kernel)
  have h415 := hg 415 (.mul 37 413) (by decide +kernel)
  have h413 := hg 413 (.mul 4 88) (by decide +kernel)
  have h408 := hg 408 (.add 400 407) (by decide +kernel)
  have h407 := hg 407 (.mul 88 88) (by decide +kernel)
  have h400 := hg 400 (.add 390 399) (by decide +kernel)
  have h399 := hg 399 (.mul 10 11) (by decide +kernel)
  have h390 := hg 390 (.mul 4 12) (by decide +kernel)
  simp only [graphOpReal] at h432 h428 h420 h416 h415 h413 h408 h407 h400 h399 h390
  simp only [h432,h428,h420,h416,h415,h413,h408,h407,h400,h399,h390]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[7]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (7:ℕ) := by
  change v 440 = _
  have h440 := hg 440 (.add 393 430) (by decide +kernel)
  have h430 := hg 430 (.add 401 421) (by decide +kernel)
  have h421 := hg 421 (.add 411 412) (by decide +kernel)
  have h412 := hg 412 (.add 402 411) (by decide +kernel)
  have h411 := hg 411 (.mul 10 88) (by decide +kernel)
  have h402 := hg 402 (.add 393 401) (by decide +kernel)
  have h401 := hg 401 (.mul 4 11) (by decide +kernel)
  have h393 := hg 393 (.mul 0 12) (by decide +kernel)
  simp only [graphOpReal] at h440 h430 h421 h412 h411 h402 h401 h393
  simp only [h440,h430,h421,h412,h411,h402,h401,h393]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[8]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (8:ℕ) := by
  change v 441 = _
  have h441 := hg 441 (.add 403 437) (by decide +kernel)
  have h437 := hg 437 (.add 431 436) (by decide +kernel)
  have h436 := hg 436 (.mul 37 434) (by decide +kernel)
  have h434 := hg 434 (.mul 4 4) (by decide +kernel)
  have h431 := hg 431 (.add 413 423) (by decide +kernel)
  have h423 := hg 423 (.add 414 422) (by decide +kernel)
  have h422 := hg 422 (.mul 10 10) (by decide +kernel)
  have h414 := hg 414 (.add 403 413) (by decide +kernel)
  have h413 := hg 413 (.mul 4 88) (by decide +kernel)
  have h403 := hg 403 (.mul 0 11) (by decide +kernel)
  simp only [graphOpReal] at h441 h437 h436 h434 h431 h423 h422 h414 h413 h403
  simp only [h441,h437,h436,h434,h431,h423,h422,h414,h413,h403]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[9]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (9:ℕ) := by
  change v 447 = _
  have h447 := hg 447 (.add 12 442) (by decide +kernel)
  have h442 := hg 442 (.add 417 433) (by decide +kernel)
  have h433 := hg 433 (.add 424 425) (by decide +kernel)
  have h425 := hg 425 (.add 418 424) (by decide +kernel)
  have h424 := hg 424 (.mul 4 10) (by decide +kernel)
  have h418 := hg 418 (.add 12 417) (by decide +kernel)
  have h417 := hg 417 (.mul 0 88) (by decide +kernel)
  simp only [graphOpReal] at h447 h442 h433 h425 h424 h418 h417
  simp only [h447,h442,h433,h425,h424,h418,h417]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[10]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (10:ℕ) := by
  change v 448 = _
  have h448 := hg 448 (.add 11 443) (by decide +kernel)
  have h443 := hg 443 (.add 426 435) (by decide +kernel)
  have h435 := hg 435 (.add 427 434) (by decide +kernel)
  have h434 := hg 434 (.mul 4 4) (by decide +kernel)
  have h427 := hg 427 (.add 11 426) (by decide +kernel)
  have h426 := hg 426 (.mul 0 10) (by decide +kernel)
  simp only [graphOpReal] at h448 h443 h435 h434 h427 h426
  simp only [h448,h443,h435,h434,h427,h426]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[11]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (11:ℕ) := by
  change v 449 = _
  have h449 := hg 449 (.add 88 444) (by decide +kernel)
  have h444 := hg 444 (.add 438 439) (by decide +kernel)
  have h439 := hg 439 (.add 88 438) (by decide +kernel)
  have h438 := hg 438 (.mul 0 4) (by decide +kernel)
  simp only [graphOpReal] at h449 h444 h439 h438
  simp only [h449,h444,h439,h438]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[12]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (12:ℕ) := by
  change v 450 = _
  have h450 := hg 450 (.add 10 446) (by decide +kernel)
  have h446 := hg 446 (.add 10 445) (by decide +kernel)
  have h445 := hg 445 (.mul 0 0) (by decide +kernel)
  simp only [graphOpReal] at h450 h446 h445
  simp only [h450,h446,h445]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[13]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (13:ℕ) := by
  change v 451 = _
  have h451 := hg 451 (.add 4 4) (by decide +kernel)
  simp only [graphOpReal] at h451
  simp only [h451]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[14]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (14:ℕ) := by
  change v 452 = _
  have h452 := hg 452 (.add 0 0) (by decide +kernel)
  simp only [graphOpReal] at h452
  simp only [h452]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeRRRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[15]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (15:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitRR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeRRRow16 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitRR[16]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (16:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitR,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitRR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeRRActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=17) sevenCubeLitRR v =
      (fun i : Fin 17 => convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitR v) (sevenLiteralVec (n:=9) sevenCubeLitR v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeRRRow00 x v hg
  · exact sevenCubeRRRow01 x v hg
  · exact sevenCubeRRRow02 x v hg
  · exact sevenCubeRRRow03 x v hg
  · exact sevenCubeRRRow04 x v hg
  · exact sevenCubeRRRow05 x v hg
  · exact sevenCubeRRRow06 x v hg
  · exact sevenCubeRRRow07 x v hg
  · exact sevenCubeRRRow08 x v hg
  · exact sevenCubeRRRow09 x v hg
  · exact sevenCubeRRRow10 x v hg
  · exact sevenCubeRRRow11 x v hg
  · exact sevenCubeRRRow12 x v hg
  · exact sevenCubeRRRow13 x v hg
  · exact sevenCubeRRRow14 x v hg
  · exact sevenCubeRRRow15 x v hg
  · exact sevenCubeRRRow16 x v hg

#print axioms sevenCubeRRActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeKKVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeKKRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[0]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (0:ℕ) := by
  change v 454 = _
  have h454 := hg 454 (.mul 37 453) (by decide +kernel)
  have h453 := hg 453 (.mul 20 20) (by decide +kernel)
  simp only [graphOpReal] at h454 h453
  simp only [h454,h453]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[1]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitKK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeKKRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[2]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (2:ℕ) := by
  change v 477 = _
  have h477 := hg 477 (.add 457 458) (by decide +kernel)
  have h458 := hg 458 (.add 453 457) (by decide +kernel)
  have h457 := hg 457 (.mul 37 456) (by decide +kernel)
  have h456 := hg 456 (.mul 20 110) (by decide +kernel)
  have h453 := hg 453 (.mul 20 20) (by decide +kernel)
  simp only [graphOpReal] at h477 h458 h457 h456 h453
  simp only [h477,h458,h457,h456,h453]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[3]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (3:ℕ) := by
  change v 465 = _
  have h465 := hg 465 (.add 455 455) (by decide +kernel)
  have h455 := hg 455 (.mul 19 20) (by decide +kernel)
  simp only [graphOpReal] at h465 h455
  simp only [h465,h455]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[4]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (4:ℕ) := by
  change v 503 = _
  have h503 := hg 503 (.add 461 482) (by decide +kernel)
  have h482 := hg 482 (.add 476 481) (by decide +kernel)
  have h481 := hg 481 (.mul 37 479) (by decide +kernel)
  have h479 := hg 479 (.mul 110 110) (by decide +kernel)
  have h476 := hg 476 (.add 456 467) (by decide +kernel)
  have h467 := hg 467 (.add 462 466) (by decide +kernel)
  have h466 := hg 466 (.mul 19 19) (by decide +kernel)
  have h462 := hg 462 (.add 456 461) (by decide +kernel)
  have h461 := hg 461 (.mul 37 460) (by decide +kernel)
  have h460 := hg 460 (.mul 20 111) (by decide +kernel)
  have h456 := hg 456 (.mul 20 110) (by decide +kernel)
  simp only [graphOpReal] at h503 h482 h481 h479 h476 h467 h466 h462 h461 h460 h456
  simp only [h503,h482,h481,h479,h476,h467,h466,h462,h461,h460,h456]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[5]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (5:ℕ) := by
  change v 492 = _
  have h492 := hg 492 (.add 459 478) (by decide +kernel)
  have h478 := hg 478 (.add 468 469) (by decide +kernel)
  have h469 := hg 469 (.add 459 468) (by decide +kernel)
  have h468 := hg 468 (.mul 19 110) (by decide +kernel)
  have h459 := hg 459 (.mul 18 20) (by decide +kernel)
  simp only [graphOpReal] at h492 h478 h469 h468 h459
  simp only [h492,h478,h469,h468,h459]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[6]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (6:ℕ) := by
  change v 506 = _
  have h506 := hg 506 (.add 487 502) (by decide +kernel)
  have h502 := hg 502 (.add 460 493) (by decide +kernel)
  have h493 := hg 493 (.add 470 488) (by decide +kernel)
  have h488 := hg 488 (.add 480 487) (by decide +kernel)
  have h487 := hg 487 (.mul 37 485) (by decide +kernel)
  have h485 := hg 485 (.mul 110 111) (by decide +kernel)
  have h480 := hg 480 (.add 471 479) (by decide +kernel)
  have h479 := hg 479 (.mul 110 110) (by decide +kernel)
  have h471 := hg 471 (.add 460 470) (by decide +kernel)
  have h470 := hg 470 (.mul 18 19) (by decide +kernel)
  have h460 := hg 460 (.mul 20 111) (by decide +kernel)
  simp only [graphOpReal] at h506 h502 h493 h488 h487 h485 h480 h479 h471 h470 h460
  simp only [h506,h502,h493,h488,h487,h485,h480,h479,h471,h470,h460]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[7]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (7:ℕ) := by
  change v 515 = _
  have h515 := hg 515 (.add 463 504) (by decide +kernel)
  have h504 := hg 504 (.add 472 494) (by decide +kernel)
  have h494 := hg 494 (.add 483 484) (by decide +kernel)
  have h484 := hg 484 (.add 473 483) (by decide +kernel)
  have h483 := hg 483 (.mul 18 110) (by decide +kernel)
  have h473 := hg 473 (.add 463 472) (by decide +kernel)
  have h472 := hg 472 (.mul 19 111) (by decide +kernel)
  have h463 := hg 463 (.mul 20 112) (by decide +kernel)
  simp only [graphOpReal] at h515 h504 h494 h484 h483 h473 h472 h463
  simp only [h515,h504,h494,h484,h483,h473,h472,h463]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[8]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (8:ℕ) := by
  change v 516 = _
  have h516 := hg 516 (.add 474 511) (by decide +kernel)
  have h511 := hg 511 (.add 505 510) (by decide +kernel)
  have h510 := hg 510 (.mul 37 508) (by decide +kernel)
  have h508 := hg 508 (.mul 111 111) (by decide +kernel)
  have h505 := hg 505 (.add 485 496) (by decide +kernel)
  have h496 := hg 496 (.add 486 495) (by decide +kernel)
  have h495 := hg 495 (.mul 18 18) (by decide +kernel)
  have h486 := hg 486 (.add 474 485) (by decide +kernel)
  have h485 := hg 485 (.mul 110 111) (by decide +kernel)
  have h474 := hg 474 (.mul 19 112) (by decide +kernel)
  simp only [graphOpReal] at h516 h511 h510 h508 h505 h496 h495 h486 h485 h474
  simp only [h516,h511,h510,h508,h505,h496,h495,h486,h485,h474]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[9]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (9:ℕ) := by
  change v 523 = _
  have h523 := hg 523 (.add 464 517) (by decide +kernel)
  have h517 := hg 517 (.add 489 507) (by decide +kernel)
  have h507 := hg 507 (.add 497 498) (by decide +kernel)
  have h498 := hg 498 (.add 490 497) (by decide +kernel)
  have h497 := hg 497 (.mul 18 111) (by decide +kernel)
  have h490 := hg 490 (.add 464 489) (by decide +kernel)
  have h489 := hg 489 (.mul 110 112) (by decide +kernel)
  have h464 := hg 464 (.mul 17 20) (by decide +kernel)
  simp only [graphOpReal] at h523 h517 h507 h498 h497 h490 h489 h464
  simp only [h523,h517,h507,h498,h497,h490,h489,h464]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[10]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (10:ℕ) := by
  change v 524 = _
  have h524 := hg 524 (.add 475 518) (by decide +kernel)
  have h518 := hg 518 (.add 499 509) (by decide +kernel)
  have h509 := hg 509 (.add 500 508) (by decide +kernel)
  have h508 := hg 508 (.mul 111 111) (by decide +kernel)
  have h500 := hg 500 (.add 475 499) (by decide +kernel)
  have h499 := hg 499 (.mul 18 112) (by decide +kernel)
  have h475 := hg 475 (.mul 17 19) (by decide +kernel)
  simp only [graphOpReal] at h524 h518 h509 h508 h500 h499 h475
  simp only [h524,h518,h509,h508,h500,h499,h475]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[11]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (11:ℕ) := by
  change v 525 = _
  have h525 := hg 525 (.add 491 519) (by decide +kernel)
  have h519 := hg 519 (.add 512 513) (by decide +kernel)
  have h513 := hg 513 (.add 491 512) (by decide +kernel)
  have h512 := hg 512 (.mul 111 112) (by decide +kernel)
  have h491 := hg 491 (.mul 17 110) (by decide +kernel)
  simp only [graphOpReal] at h525 h519 h513 h512 h491
  simp only [h525,h519,h513,h512,h491]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[12]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (12:ℕ) := by
  change v 526 = _
  have h526 := hg 526 (.add 501 521) (by decide +kernel)
  have h521 := hg 521 (.add 501 520) (by decide +kernel)
  have h520 := hg 520 (.mul 112 112) (by decide +kernel)
  have h501 := hg 501 (.mul 17 18) (by decide +kernel)
  simp only [graphOpReal] at h526 h521 h520 h501
  simp only [h526,h521,h520,h501]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[13]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (13:ℕ) := by
  change v 527 = _
  have h527 := hg 527 (.add 514 514) (by decide +kernel)
  have h514 := hg 514 (.mul 17 111) (by decide +kernel)
  simp only [graphOpReal] at h527 h514
  simp only [h527,h514]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[14]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (14:ℕ) := by
  change v 528 = _
  have h528 := hg 528 (.add 522 522) (by decide +kernel)
  have h522 := hg 522 (.mul 17 112) (by decide +kernel)
  simp only [graphOpReal] at h528 h522
  simp only [h528,h522]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[15]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (15:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitKK,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeKKRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitKK[16]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (16:ℕ) := by
  change v 529 = _
  have h529 := hg 529 (.mul 17 17) (by decide +kernel)
  simp only [graphOpReal] at h529
  simp only [h529]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeKKActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=17) sevenCubeLitKK v =
      (fun i : Fin 17 => convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitK v) (sevenLiteralVec (n:=9) sevenCubeLitK v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeKKRow00 x v hg
  · exact sevenCubeKKRow01 x v hg
  · exact sevenCubeKKRow02 x v hg
  · exact sevenCubeKKRow03 x v hg
  · exact sevenCubeKKRow04 x v hg
  · exact sevenCubeKKRow05 x v hg
  · exact sevenCubeKKRow06 x v hg
  · exact sevenCubeKKRow07 x v hg
  · exact sevenCubeKKRow08 x v hg
  · exact sevenCubeKKRow09 x v hg
  · exact sevenCubeKKRow10 x v hg
  · exact sevenCubeKKRow11 x v hg
  · exact sevenCubeKKRow12 x v hg
  · exact sevenCubeKKRow13 x v hg
  · exact sevenCubeKKRow14 x v hg
  · exact sevenCubeKKRow15 x v hg
  · exact sevenCubeKKRow16 x v hg

#print axioms sevenCubeKKActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeAVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeARow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[0]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (0:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (0:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (0:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (0:ℕ)) := by
  change v 592 = _
  have h592 := hg 592 (.add 562 591) (by decide +kernel)
  have h591 := hg 591 (.mul 21 531) (by decide +kernel)
  have h562 := hg 562 (.add 114 561) (by decide +kernel)
  have h561 := hg 561 (.mul 75 307) (by decide +kernel)
  have h531 := hg 531 (.add 384 530) (by decide +kernel)
  have h530 := hg 530 (.mul 75 454) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h592 h591 h562 h561 h531 h530 h75
  simp only [h592,h591,h562,h561,h531,h530,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[1]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (1:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (1:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (1:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (1:ℕ)) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad,sevenCubeLitA,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeARow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[2]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (2:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (2:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (2:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (2:ℕ)) := by
  change v 594 = _
  have h594 := hg 594 (.add 564 593) (by decide +kernel)
  have h593 := hg 593 (.mul 21 533) (by decide +kernel)
  have h564 := hg 564 (.add 151 563) (by decide +kernel)
  have h563 := hg 563 (.mul 75 330) (by decide +kernel)
  have h533 := hg 533 (.add 405 532) (by decide +kernel)
  have h532 := hg 532 (.mul 75 477) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h594 h593 h564 h563 h533 h532 h75
  simp only [h594,h593,h564,h563,h533,h532,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[3]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (3:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (3:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (3:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (3:ℕ)) := by
  change v 596 = _
  have h596 := hg 596 (.add 566 595) (by decide +kernel)
  have h595 := hg 595 (.mul 21 535) (by decide +kernel)
  have h566 := hg 566 (.add 132 565) (by decide +kernel)
  have h565 := hg 565 (.mul 75 318) (by decide +kernel)
  have h535 := hg 535 (.add 394 534) (by decide +kernel)
  have h534 := hg 534 (.mul 75 465) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h596 h595 h566 h565 h535 h534 h75
  simp only [h596,h595,h566,h565,h535,h534,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[4]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (4:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (4:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (4:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (4:ℕ)) := by
  change v 598 = _
  have h598 := hg 598 (.add 568 597) (by decide +kernel)
  have h597 := hg 597 (.mul 21 537) (by decide +kernel)
  have h568 := hg 568 (.add 195 567) (by decide +kernel)
  have h567 := hg 567 (.mul 75 356) (by decide +kernel)
  have h537 := hg 537 (.add 429 536) (by decide +kernel)
  have h536 := hg 536 (.mul 75 503) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h598 h597 h568 h567 h537 h536 h75
  simp only [h598,h597,h568,h567,h537,h536,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[5]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (5:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (5:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (5:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (5:ℕ)) := by
  change v 600 = _
  have h600 := hg 600 (.add 570 599) (by decide +kernel)
  have h599 := hg 599 (.mul 21 539) (by decide +kernel)
  have h570 := hg 570 (.add 177 569) (by decide +kernel)
  have h569 := hg 569 (.mul 75 345) (by decide +kernel)
  have h539 := hg 539 (.add 419 538) (by decide +kernel)
  have h538 := hg 538 (.mul 75 492) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h600 h599 h570 h569 h539 h538 h75
  simp only [h600,h599,h570,h569,h539,h538,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[6]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (6:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (6:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (6:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (6:ℕ)) := by
  change v 602 = _
  have h602 := hg 602 (.add 572 601) (by decide +kernel)
  have h601 := hg 601 (.mul 21 541) (by decide +kernel)
  have h572 := hg 572 (.add 234 571) (by decide +kernel)
  have h571 := hg 571 (.mul 75 359) (by decide +kernel)
  have h541 := hg 541 (.add 432 540) (by decide +kernel)
  have h540 := hg 540 (.mul 75 506) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h602 h601 h572 h571 h541 h540 h75
  simp only [h602,h601,h572,h571,h541,h540,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[7]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (7:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (7:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (7:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (7:ℕ)) := by
  change v 604 = _
  have h604 := hg 604 (.add 574 603) (by decide +kernel)
  have h603 := hg 603 (.mul 21 543) (by decide +kernel)
  have h574 := hg 574 (.add 218 573) (by decide +kernel)
  have h573 := hg 573 (.mul 75 368) (by decide +kernel)
  have h543 := hg 543 (.add 440 542) (by decide +kernel)
  have h542 := hg 542 (.mul 75 515) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h604 h603 h574 h573 h543 h542 h75
  simp only [h604,h603,h574,h573,h543,h542,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[8]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (8:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (8:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (8:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (8:ℕ)) := by
  change v 606 = _
  have h606 := hg 606 (.add 576 605) (by decide +kernel)
  have h605 := hg 605 (.mul 21 545) (by decide +kernel)
  have h576 := hg 576 (.add 268 575) (by decide +kernel)
  have h575 := hg 575 (.mul 75 369) (by decide +kernel)
  have h545 := hg 545 (.add 441 544) (by decide +kernel)
  have h544 := hg 544 (.mul 75 516) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h606 h605 h576 h575 h545 h544 h75
  simp only [h606,h605,h576,h575,h545,h544,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[9]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (9:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (9:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (9:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (9:ℕ)) := by
  change v 608 = _
  have h608 := hg 608 (.add 578 607) (by decide +kernel)
  have h607 := hg 607 (.mul 21 547) (by decide +kernel)
  have h578 := hg 578 (.add 254 577) (by decide +kernel)
  have h577 := hg 577 (.mul 75 376) (by decide +kernel)
  have h547 := hg 547 (.add 447 546) (by decide +kernel)
  have h546 := hg 546 (.mul 75 523) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h608 h607 h578 h577 h547 h546 h75
  simp only [h608,h607,h578,h577,h547,h546,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[10]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (10:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (10:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (10:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (10:ℕ)) := by
  change v 610 = _
  have h610 := hg 610 (.add 580 609) (by decide +kernel)
  have h609 := hg 609 (.mul 21 549) (by decide +kernel)
  have h580 := hg 580 (.add 271 579) (by decide +kernel)
  have h579 := hg 579 (.mul 75 377) (by decide +kernel)
  have h549 := hg 549 (.add 448 548) (by decide +kernel)
  have h548 := hg 548 (.mul 75 524) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h610 h609 h580 h579 h549 h548 h75
  simp only [h610,h609,h580,h579,h549,h548,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[11]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (11:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (11:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (11:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (11:ℕ)) := by
  change v 612 = _
  have h612 := hg 612 (.add 582 611) (by decide +kernel)
  have h611 := hg 611 (.mul 21 551) (by decide +kernel)
  have h582 := hg 582 (.add 285 581) (by decide +kernel)
  have h581 := hg 581 (.mul 75 378) (by decide +kernel)
  have h551 := hg 551 (.add 449 550) (by decide +kernel)
  have h550 := hg 550 (.mul 75 525) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h612 h611 h582 h581 h551 h550 h75
  simp only [h612,h611,h582,h581,h551,h550,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[12]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (12:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (12:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (12:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (12:ℕ)) := by
  change v 614 = _
  have h614 := hg 614 (.add 584 613) (by decide +kernel)
  have h613 := hg 613 (.mul 21 553) (by decide +kernel)
  have h584 := hg 584 (.add 286 583) (by decide +kernel)
  have h583 := hg 583 (.mul 75 379) (by decide +kernel)
  have h553 := hg 553 (.add 450 552) (by decide +kernel)
  have h552 := hg 552 (.mul 75 526) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h614 h613 h584 h583 h553 h552 h75
  simp only [h614,h613,h584,h583,h553,h552,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[13]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (13:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (13:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (13:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (13:ℕ)) := by
  change v 616 = _
  have h616 := hg 616 (.add 586 615) (by decide +kernel)
  have h615 := hg 615 (.mul 21 555) (by decide +kernel)
  have h586 := hg 586 (.add 296 585) (by decide +kernel)
  have h585 := hg 585 (.mul 75 380) (by decide +kernel)
  have h555 := hg 555 (.add 451 554) (by decide +kernel)
  have h554 := hg 554 (.mul 75 527) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h616 h615 h586 h585 h555 h554 h75
  simp only [h616,h615,h586,h585,h555,h554,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[14]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (14:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (14:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (14:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (14:ℕ)) := by
  change v 618 = _
  have h618 := hg 618 (.add 588 617) (by decide +kernel)
  have h617 := hg 617 (.mul 21 557) (by decide +kernel)
  have h588 := hg 588 (.add 297 587) (by decide +kernel)
  have h587 := hg 587 (.mul 75 381) (by decide +kernel)
  have h557 := hg 557 (.add 452 556) (by decide +kernel)
  have h556 := hg 556 (.mul 75 528) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h618 h617 h588 h587 h557 h556 h75
  simp only [h618,h617,h588,h587,h557,h556,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[15]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (15:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (15:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (15:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (15:ℕ)) := by
  change v 298 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[16]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (16:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (16:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (16:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (16:ℕ)) := by
  change v 620 = _
  have h620 := hg 620 (.add 590 619) (by decide +kernel)
  have h619 := hg 619 (.mul 21 560) (by decide +kernel)
  have h590 := hg 590 (.add 299 589) (by decide +kernel)
  have h589 := hg 589 (.mul 75 382) (by decide +kernel)
  have h560 := hg 560 (.add 558 559) (by decide +kernel)
  have h559 := hg 559 (.const 1 1) (by decide +kernel)
  have h558 := hg 558 (.mul 75 529) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h620 h619 h590 h589 h560 h559 h558 h75
  simp only [h620,h619,h590,h589,h560,h559,h558,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow17 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[17]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (17:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (17:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (17:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (17:ℕ)) := by
  change v 300 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow18 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[18]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (18:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (18:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (18:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (18:ℕ)) := by
  change v 301 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[19]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (19:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (19:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (19:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (19:ℕ)) := by
  change v 302 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[20]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (20:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (20:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (20:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (20:ℕ)) := by
  change v 303 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow21 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[21]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (21:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (21:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (21:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (21:ℕ)) := by
  change v 304 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow22 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[22]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (22:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (22:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (22:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (22:ℕ)) := by
  change v 305 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad]

theorem sevenCubeARow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[23]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (23:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (23:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (23:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (23:ℕ)) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad,sevenCubeLitA,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeARow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitA[24]! v = zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) (24:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) (24:ℕ) + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) (24:ℕ) - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) (24:ℕ)) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitMM,sevenCubeLitNN,sevenCubeLitRR,sevenCubeLitKK,zeroPad,sevenCubeLitA,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeAActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=25) sevenCubeLitA v =
      (fun i : Fin 25 => zeroPad (sevenLiteralVec (n:=25) sevenCubeLitMM v) i.val - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitNN v) i.val + v 21 * (zeroPad (sevenLiteralVec (n:=17) sevenCubeLitRR v) i.val - zeroPad (sevenLiteralVec (n:=17) sevenCubeLitKK v) i.val)) := by
  funext i
  fin_cases i
  · exact sevenCubeARow00 x v hg
  · exact sevenCubeARow01 x v hg
  · exact sevenCubeARow02 x v hg
  · exact sevenCubeARow03 x v hg
  · exact sevenCubeARow04 x v hg
  · exact sevenCubeARow05 x v hg
  · exact sevenCubeARow06 x v hg
  · exact sevenCubeARow07 x v hg
  · exact sevenCubeARow08 x v hg
  · exact sevenCubeARow09 x v hg
  · exact sevenCubeARow10 x v hg
  · exact sevenCubeARow11 x v hg
  · exact sevenCubeARow12 x v hg
  · exact sevenCubeARow13 x v hg
  · exact sevenCubeARow14 x v hg
  · exact sevenCubeARow15 x v hg
  · exact sevenCubeARow16 x v hg
  · exact sevenCubeARow17 x v hg
  · exact sevenCubeARow18 x v hg
  · exact sevenCubeARow19 x v hg
  · exact sevenCubeARow20 x v hg
  · exact sevenCubeARow21 x v hg
  · exact sevenCubeARow22 x v hg
  · exact sevenCubeARow23 x v hg
  · exact sevenCubeARow24 x v hg

#print axioms sevenCubeAActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeBMergedPart00.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeBRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[0]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (0:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (0:ℕ) := by
  change v 868 = _
  have h868 := hg 868 (.add 622 867) (by decide +kernel)
  have h867 := hg 867 (.mul 75 767) (by decide +kernel)
  have h767 := hg 767 (.mul 37 766) (by decide +kernel)
  have h766 := hg 766 (.mul 16 20) (by decide +kernel)
  have h622 := hg 622 (.mul 37 621) (by decide +kernel)
  have h621 := hg 621 (.mul 9 12) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h868 h867 h767 h766 h622 h621 h75
  simp only [h868,h867,h767,h766,h622,h621,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[1]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (1:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (1:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitB,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeBRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[2]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (2:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (2:ℕ) := by
  change v 870 = _
  have h870 := hg 870 (.add 646 869) (by decide +kernel)
  have h869 := hg 869 (.mul 75 793) (by decide +kernel)
  have h793 := hg 793 (.add 771 792) (by decide +kernel)
  have h792 := hg 792 (.mul 37 790) (by decide +kernel)
  have h790 := hg 790 (.mul 20 107) (by decide +kernel)
  have h771 := hg 771 (.add 766 770) (by decide +kernel)
  have h770 := hg 770 (.mul 37 769) (by decide +kernel)
  have h769 := hg 769 (.mul 16 110) (by decide +kernel)
  have h766 := hg 766 (.mul 16 20) (by decide +kernel)
  have h646 := hg 646 (.add 626 645) (by decide +kernel)
  have h645 := hg 645 (.mul 37 643) (by decide +kernel)
  have h643 := hg 643 (.mul 12 104) (by decide +kernel)
  have h626 := hg 626 (.add 621 625) (by decide +kernel)
  have h625 := hg 625 (.mul 37 624) (by decide +kernel)
  have h624 := hg 624 (.mul 9 88) (by decide +kernel)
  have h621 := hg 621 (.mul 9 12) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h870 h869 h793 h792 h790 h771 h770 h769 h766 h646 h645 h643 h626 h625 h624 h621 h75
  simp only [h870,h869,h793,h792,h790,h771,h770,h769,h766,h646,h645,h643,h626,h625,h624,h621,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[3]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (3:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (3:ℕ) := by
  change v 872 = _
  have h872 := hg 872 (.add 633 871) (by decide +kernel)
  have h871 := hg 871 (.mul 75 779) (by decide +kernel)
  have h779 := hg 779 (.add 768 778) (by decide +kernel)
  have h778 := hg 778 (.mul 15 20) (by decide +kernel)
  have h768 := hg 768 (.mul 16 19) (by decide +kernel)
  have h633 := hg 633 (.add 623 632) (by decide +kernel)
  have h632 := hg 632 (.mul 8 12) (by decide +kernel)
  have h623 := hg 623 (.mul 9 11) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h872 h871 h779 h778 h768 h633 h632 h623 h75
  simp only [h872,h871,h779,h778,h768,h633,h632,h623,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[4]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (4:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (4:ℕ) := by
  change v 874 = _
  have h874 := hg 874 (.add 676 873) (by decide +kernel)
  have h873 := hg 873 (.mul 75 825) (by decide +kernel)
  have h825 := hg 825 (.add 799 824) (by decide +kernel)
  have h824 := hg 824 (.mul 37 822) (by decide +kernel)
  have h822 := hg 822 (.mul 20 108) (by decide +kernel)
  have h799 := hg 799 (.add 791 798) (by decide +kernel)
  have h798 := hg 798 (.mul 37 796) (by decide +kernel)
  have h796 := hg 796 (.mul 107 110) (by decide +kernel)
  have h791 := hg 791 (.add 781 790) (by decide +kernel)
  have h790 := hg 790 (.mul 20 107) (by decide +kernel)
  have h781 := hg 781 (.add 775 780) (by decide +kernel)
  have h780 := hg 780 (.mul 15 19) (by decide +kernel)
  have h775 := hg 775 (.add 769 774) (by decide +kernel)
  have h774 := hg 774 (.mul 37 773) (by decide +kernel)
  have h773 := hg 773 (.mul 16 111) (by decide +kernel)
  have h769 := hg 769 (.mul 16 110) (by decide +kernel)
  have h676 := hg 676 (.add 652 675) (by decide +kernel)
  have h675 := hg 675 (.mul 37 673) (by decide +kernel)
  have h673 := hg 673 (.mul 12 105) (by decide +kernel)
  have h652 := hg 652 (.add 644 651) (by decide +kernel)
  have h651 := hg 651 (.mul 37 649) (by decide +kernel)
  have h649 := hg 649 (.mul 88 104) (by decide +kernel)
  have h644 := hg 644 (.add 635 643) (by decide +kernel)
  have h643 := hg 643 (.mul 12 104) (by decide +kernel)
  have h635 := hg 635 (.add 630 634) (by decide +kernel)
  have h634 := hg 634 (.mul 8 11) (by decide +kernel)
  have h630 := hg 630 (.add 624 629) (by decide +kernel)
  have h629 := hg 629 (.mul 37 628) (by decide +kernel)
  have h628 := hg 628 (.mul 4 9) (by decide +kernel)
  have h624 := hg 624 (.mul 9 88) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h874 h873 h825 h824 h822 h799 h798 h796 h791 h790 h781 h780 h775 h774 h773 h769 h676 h675 h673 h652 h651 h649 h644 h643 h635 h634 h630 h629 h628 h624 h75
  simp only [h874,h873,h825,h824,h822,h799,h798,h796,h791,h790,h781,h780,h775,h774,h773,h769,h676,h675,h673,h652,h651,h649,h644,h643,h635,h634,h630,h629,h628,h624,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[5]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (5:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (5:ℕ) := by
  change v 876 = _
  have h876 := hg 876 (.add 662 875) (by decide +kernel)
  have h875 := hg 875 (.mul 75 810) (by decide +kernel)
  have h810 := hg 810 (.add 795 809) (by decide +kernel)
  have h809 := hg 809 (.mul 14 20) (by decide +kernel)
  have h795 := hg 795 (.add 783 794) (by decide +kernel)
  have h794 := hg 794 (.mul 19 107) (by decide +kernel)
  have h783 := hg 783 (.add 772 782) (by decide +kernel)
  have h782 := hg 782 (.mul 15 110) (by decide +kernel)
  have h772 := hg 772 (.mul 16 18) (by decide +kernel)
  have h662 := hg 662 (.add 648 661) (by decide +kernel)
  have h661 := hg 661 (.mul 7 12) (by decide +kernel)
  have h648 := hg 648 (.add 637 647) (by decide +kernel)
  have h647 := hg 647 (.mul 11 104) (by decide +kernel)
  have h637 := hg 637 (.add 627 636) (by decide +kernel)
  have h636 := hg 636 (.mul 8 88) (by decide +kernel)
  have h627 := hg 627 (.mul 9 10) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h876 h875 h810 h809 h795 h794 h783 h782 h772 h662 h661 h648 h647 h637 h636 h627 h75
  simp only [h876,h875,h810,h809,h795,h794,h783,h782,h772,h662,h661,h648,h647,h637,h636,h627,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[6]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (6:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (6:ℕ) := by
  change v 878 = _
  have h878 := hg 878 (.add 706 877) (by decide +kernel)
  have h877 := hg 877 (.mul 75 831) (by decide +kernel)
  have h831 := hg 831 (.add 823 830) (by decide +kernel)
  have h830 := hg 830 (.mul 37 828) (by decide +kernel)
  have h828 := hg 828 (.mul 108 110) (by decide +kernel)
  have h823 := hg 823 (.add 812 822) (by decide +kernel)
  have h822 := hg 822 (.mul 20 108) (by decide +kernel)
  have h812 := hg 812 (.add 805 811) (by decide +kernel)
  have h811 := hg 811 (.mul 14 19) (by decide +kernel)
  have h805 := hg 805 (.add 797 804) (by decide +kernel)
  have h804 := hg 804 (.mul 37 802) (by decide +kernel)
  have h802 := hg 802 (.mul 107 111) (by decide +kernel)
  have h797 := hg 797 (.add 785 796) (by decide +kernel)
  have h796 := hg 796 (.mul 107 110) (by decide +kernel)
  have h785 := hg 785 (.add 773 784) (by decide +kernel)
  have h784 := hg 784 (.mul 15 18) (by decide +kernel)
  have h773 := hg 773 (.mul 16 111) (by decide +kernel)
  have h706 := hg 706 (.add 682 705) (by decide +kernel)
  have h705 := hg 705 (.mul 37 703) (by decide +kernel)
  have h703 := hg 703 (.mul 12 92) (by decide +kernel)
  have h682 := hg 682 (.add 674 681) (by decide +kernel)
  have h681 := hg 681 (.mul 37 679) (by decide +kernel)
  have h679 := hg 679 (.mul 88 105) (by decide +kernel)
  have h674 := hg 674 (.add 664 673) (by decide +kernel)
  have h673 := hg 673 (.mul 12 105) (by decide +kernel)
  have h664 := hg 664 (.add 658 663) (by decide +kernel)
  have h663 := hg 663 (.mul 7 11) (by decide +kernel)
  have h658 := hg 658 (.add 650 657) (by decide +kernel)
  have h657 := hg 657 (.mul 37 655) (by decide +kernel)
  have h655 := hg 655 (.mul 4 104) (by decide +kernel)
  have h650 := hg 650 (.add 639 649) (by decide +kernel)
  have h649 := hg 649 (.mul 88 104) (by decide +kernel)
  have h639 := hg 639 (.add 628 638) (by decide +kernel)
  have h638 := hg 638 (.mul 8 10) (by decide +kernel)
  have h628 := hg 628 (.mul 4 9) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h878 h877 h831 h830 h828 h823 h822 h812 h811 h805 h804 h802 h797 h796 h785 h784 h773 h706 h705 h703 h682 h681 h679 h674 h673 h664 h663 h658 h657 h655 h650 h649 h639 h638 h628 h75
  simp only [h878,h877,h831,h830,h828,h823,h822,h812,h811,h805,h804,h802,h797,h796,h785,h784,h773,h706,h705,h703,h682,h681,h679,h674,h673,h664,h663,h658,h657,h655,h650,h649,h639,h638,h628,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[7]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (7:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (7:ℕ) := by
  change v 880 = _
  have h880 := hg 880 (.add 692 879) (by decide +kernel)
  have h879 := hg 879 (.mul 75 842) (by decide +kernel)
  have h842 := hg 842 (.add 827 841) (by decide +kernel)
  have h841 := hg 841 (.mul 20 109) (by decide +kernel)
  have h827 := hg 827 (.add 814 826) (by decide +kernel)
  have h826 := hg 826 (.mul 19 108) (by decide +kernel)
  have h814 := hg 814 (.add 801 813) (by decide +kernel)
  have h813 := hg 813 (.mul 14 110) (by decide +kernel)
  have h801 := hg 801 (.add 787 800) (by decide +kernel)
  have h800 := hg 800 (.mul 18 107) (by decide +kernel)
  have h787 := hg 787 (.add 776 786) (by decide +kernel)
  have h786 := hg 786 (.mul 15 111) (by decide +kernel)
  have h776 := hg 776 (.mul 16 112) (by decide +kernel)
  have h692 := hg 692 (.add 678 691) (by decide +kernel)
  have h691 := hg 691 (.mul 12 106) (by decide +kernel)
  have h678 := hg 678 (.add 666 677) (by decide +kernel)
  have h677 := hg 677 (.mul 11 105) (by decide +kernel)
  have h666 := hg 666 (.add 654 665) (by decide +kernel)
  have h665 := hg 665 (.mul 7 88) (by decide +kernel)
  have h654 := hg 654 (.add 641 653) (by decide +kernel)
  have h653 := hg 653 (.mul 10 104) (by decide +kernel)
  have h641 := hg 641 (.add 631 640) (by decide +kernel)
  have h640 := hg 640 (.mul 4 8) (by decide +kernel)
  have h631 := hg 631 (.mul 0 9) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h880 h879 h842 h841 h827 h826 h814 h813 h801 h800 h787 h786 h776 h692 h691 h678 h677 h666 h665 h654 h653 h641 h640 h631 h75
  simp only [h880,h879,h842,h841,h827,h826,h814,h813,h801,h800,h787,h786,h776,h692,h691,h678,h677,h666,h665,h654,h653,h641,h640,h631,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[8]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (8:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (8:ℕ) := by
  change v 882 = _
  have h882 := hg 882 (.add 733 881) (by decide +kernel)
  have h881 := hg 881 (.mul 75 844) (by decide +kernel)
  have h844 := hg 844 (.add 837 843) (by decide +kernel)
  have h843 := hg 843 (.mul 19 109) (by decide +kernel)
  have h837 := hg 837 (.add 829 836) (by decide +kernel)
  have h836 := hg 836 (.mul 37 834) (by decide +kernel)
  have h834 := hg 834 (.mul 108 111) (by decide +kernel)
  have h829 := hg 829 (.add 816 828) (by decide +kernel)
  have h828 := hg 828 (.mul 108 110) (by decide +kernel)
  have h816 := hg 816 (.add 803 815) (by decide +kernel)
  have h815 := hg 815 (.mul 14 18) (by decide +kernel)
  have h803 := hg 803 (.add 788 802) (by decide +kernel)
  have h802 := hg 802 (.mul 107 111) (by decide +kernel)
  have h788 := hg 788 (.mul 15 112) (by decide +kernel)
  have h733 := hg 733 (.add 712 732) (by decide +kernel)
  have h732 := hg 732 (.mul 37 730) (by decide +kernel)
  have h730 := hg 730 (.mul 12 93) (by decide +kernel)
  have h712 := hg 712 (.add 704 711) (by decide +kernel)
  have h711 := hg 711 (.mul 37 709) (by decide +kernel)
  have h709 := hg 709 (.mul 88 92) (by decide +kernel)
  have h704 := hg 704 (.add 694 703) (by decide +kernel)
  have h703 := hg 703 (.mul 12 92) (by decide +kernel)
  have h694 := hg 694 (.add 688 693) (by decide +kernel)
  have h693 := hg 693 (.mul 11 106) (by decide +kernel)
  have h688 := hg 688 (.add 680 687) (by decide +kernel)
  have h687 := hg 687 (.mul 37 685) (by decide +kernel)
  have h685 := hg 685 (.mul 4 105) (by decide +kernel)
  have h680 := hg 680 (.add 668 679) (by decide +kernel)
  have h679 := hg 679 (.mul 88 105) (by decide +kernel)
  have h668 := hg 668 (.add 656 667) (by decide +kernel)
  have h667 := hg 667 (.mul 7 10) (by decide +kernel)
  have h656 := hg 656 (.add 642 655) (by decide +kernel)
  have h655 := hg 655 (.mul 4 104) (by decide +kernel)
  have h642 := hg 642 (.mul 0 8) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h882 h881 h844 h843 h837 h836 h834 h829 h828 h816 h815 h803 h802 h788 h733 h732 h730 h712 h711 h709 h704 h703 h694 h693 h688 h687 h685 h680 h679 h668 h667 h656 h655 h642 h75
  simp only [h882,h881,h844,h843,h837,h836,h834,h829,h828,h816,h815,h803,h802,h788,h733,h732,h730,h712,h711,h709,h704,h703,h694,h693,h688,h687,h685,h680,h679,h668,h667,h656,h655,h642,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end
