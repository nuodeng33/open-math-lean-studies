"""Low-field necessity and lossless four-form detection from actual operators."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
import argparse
PINS={"mathlib":"58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf","plausible":"a8bf4891aaf66ddc65658bd750547a9bf92d24e9","LeanSearchClient":"bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c","importGraph":"f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4","proofwidgets":"b73b2425e20b658d63cd5ae2ed30be6348834470","aesop":"ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2","Qq":"18f91fdfbd847b5caa9f53cab0431d61a070bb7e","batteries":"18769424d1fbdc9c879be31a1c59d2f3aa5622b1","Cli":"34f029c3662d55f9d83b8231c636030769aaa555"}
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
BASE=["KSFinalExterior","KSFinalScale","KSFinalPeriod","KSFinalParity","KSFinalSpin","KSFinalObserve","KSFinalWords","KSFinalFormula","KSFinalDimension","KSFinalSeparation","KSFinalFrame","KSFinalAssemble","KSFinalDecode","KSFinalEncode","KSFinalProjection","KSFinalRetraction","KSFinalTensor","KSFinalComponents","KSFinalPowers","KSFinalTransfer","KSFinalBands","KSFinalFamily","KSFinalSigns","KSFinalCentralizer","KSFinalTrace","KSFinalExtract","KSFinalNorm","KSFinalThirtyTwo","KSFinalCheck"]
EXTRA=["KSFinalRigidity","KSFinalOdd","KSFinalGram","KSFinalFour","KSFinalAction","KSFinalActAlt","KSFinalEvenBasis","KSFinalEvenTrace","KSFinalNondeg","KSFinalFilter","KSFinalSpectrum","KSFinalProjector","KSFinalMask","KSFinalAdjoint","KSFinalResponse","KSFinalCup","KSFinalForm","KSFinalOmega","KSFinalDetect","KSFinalRead","KSFinalIdentify","KSFinalSkew","KSFinalModel","KSFinalRegular","KSFinalInverse","KSFinalInvariant","KSFinalCoordinates","KSFinalAlternating","KSFinalFourForm","KSFinalCircle","KSFinalVisible","KSFinalInternal","KSFinalPowerCheck"]
SHARP=["KSFinalTriple","KSFinalDegree","KSFinalWitness","KSFinalAmplified","KSFinalCost","KSFinalMeasured","KSFinalTransport","KSFinalFlatten","KSFinalSharp","KSFinalCompanion","KSFinalResidual","KSFinalCostLaw","KSFinalRight","KSFinalBivector","KSFinalSupply","KSFinalFourSigns","KSFinalExact","KSFinalSharpCheck"]
AMBIENT=["KSFinalAdjTrace","KSFinalReverse","KSFinalCenterTrace","KSFinalMultiplicity","KSFinalAxisSigns","KSFinalAxisFixed","KSFinalCommonCenter","KSFinalWitness32","KSFinalAllowed","KSFinalFilter32","KSFinalDegree32","KSFinalPacket32","KSFinalAmbient","KSFinalWeighted","KSFinalModes","KSFinalModeList","KSFinalCriterion","KSFinalRoots","KSFinalInterpolation","KSFinalUniqueWeight","KSFinalSwitch","KSFinalTable","KSFinalDiagram","KSFinalApplied","KSFinalReadout","KSFinalEightTarget","KSFinalRationalSwitch","KSFinalAmbientCheck"]
ONCE=["KSFinalCasimir","KSFinalDualBasis","KSFinalCenterScalar","KSFinalAverage","KSFinalNineFrame","KSFinalWordAverage","KSFinalMarker","KSFinalOneMode","KSFinalOneRead","KSFinalUniform","KSFinalTranspose","KSFinalOriginal","KSFinalOncePeriod","KSFinalShared","KSFinalBlind","KSFinalLanguage","KSFinalNoZero","KSFinalOnceCost","KSFinalSeven","KSFinalSevenTest","KSFinalAllPeriods","KSFinalReadCost","KSFinalOnceCheck"]
TABLES={"NineEdges":"Nine","NineCuts":"Nine","NineData":"Nine","NineMinor":"Nine","NineCompute":"Nine","NineLift":"Nine","NineProbe":"Nine","NineSpin":"Nine","NineMark":"Nine","KSFullRows":"KSFull","KSFullGauss":"KSFull","KSFullM0":"KSFull","KSFullM1":"KSFull","KSFullM2":"KSFull","KSFullM3":"KSFull","KSFullY0":"KSFull","KSFullY1":"KSFull","KSFullY2":"KSFull","KSFullY3":"KSFull","KSFullX0":"KSFull","KSFullX1":"KSFull","KSFullX2":"KSFull","KSFullX3":"KSFull","KSFullMoment":"KSFull","KSFullPolar":"KSFull","KSFullSix":"KSFull","KSFullCross":"KSFull","KSFullInf":"KSFull","KSFullSigned":"KSFull","KSFullColumns":"KSFull","KSFullClosure":"KSFull","KSFullSpin":"KSFull","KSFullBorder":"KSFull","KSFullMinor":"KSFull","KSFullSlot":"KSFull","KSFullSlots":"KSFull","KSFullOdd":"KSFull","KSFullRead":"KSFull","KSFullTransform":"KSFull","KSFullAxes":"KSSpectral","KSFullFilter":"KSSpectral","KSFullSeparation":"KSSpectral","KSFullSystems":"KSSpectral","KSFullBand":"KSSpectral","KSFullObservable":"KSSpectral","KSFullRational":"KSSpectral","KSFullDecode":"KSSpectral","KSFullFrame":"KSSpectral","KSFullSplit":"KSSpectral","KSFullCoreSpin":"KSSpectral","KSFullTyped":"KSSpectral","KSFullAxisSpin":"KSSpectral","KSFullHodge":"KSSpectral","KSFullExtension":"KSSpectral","KSFullPeriodV":"KSSpectral","KSFullBridge":"KSSpectral","KSFullEndpoint":"KSSpectral","KSFullReflection":"KSMotion","KSFullOrbit":"KSMotion","KSFullCovariant":"KSMotion","KSFullConformal":"KSMotion","KSFullDense":"KSMotion","KSFullRationalMove":"KSMotion","KSFullReach":"KSMotion","KSFullThreePlane":"KSMotion","KSFullNormals":"KSMotion","KSFullOriented":"KSMotion","KSFullTurns":"KSMotion","KSFullAnchor":"KSMotion","KSFullEnergy":"KSEnergy","KSFullDefect":"KSEnergy","KSFullCharge":"KSEnergy","KSFullMetric":"KSEnergy","KSFullIntegral":"KSEnergy","KSFullTransport":"KSEnergy","KSFullCalibrate":"KSEnergy","KSFullVolume":"KSEnergy","KSFullOrientMetric":"KSEnergy","KSFullUnit":"KSEnergy","KSFullPositive":"KSEnergy","KSFullMetricOpen":"KSEnergy","KSFullFredholm":"KSEnergy","KSFullTriangular":"KSEnergy","KSFullGauge":"KSEnergy","KSFullStages":"KSEnergy","KSFullTravel":"KSEnergy","KSFullOpen":"KSEnergy","KSFullSandwich":"KSEnergy","KSFullPolarized":"KSEnergy","KSFullPullPolar":"KSEnergy","KSFullMarked":"KSEnergy"}
HALF=["KSFinalEnergy","KSFinalPairedCost","KSFinalBalance","KSFinalFrobenius","KSFinalSides","KSFinalMetric","KSFinalMetricProjection","KSFinalHalf","KSFinalTableAdjoint","KSFinalHalfTable","KSFinalStableWords","KSFinalMarkedLower","KSFinalMarkedUpper","KSFinalCompensation","KSFinalOblique","KSFinalObliqueBound","KSFinalNullLines","KSFinalPlaneMetric","KSFinalUnmarked","KSFinalInvariantLine","KSFinalFourCosts","KSFinalScaling","KSFinalBoost","KSFinalNonlinear","KSFinalTransportLaw","KSFinalMixed","KSFinalEquivariance","KSFinalTwoPairs","KSFinalFramePair","KSFinalSmallFrames","KSFinalPairProduct","KSFinalPairExpansion","KSFinalFrameKernel","KSFinalSharpFour","KSFinalCombined","KSFinalHalfCheck"]
QUARTIC=["KSFinalRadicals","KSFinalQuarticField","KSFinalParameters","KSFinalDominance","KSFinalQuarticFrame","KSFinalQuarticExpand","KSFinalQuarticCoefficients","KSFinalQuarticDominant","KSFinalQuarticSignals","KSFinalQuarticRecovery","KSFinalQuarticRank","KSFinalQuarticResult","KSFinalDivisors","KSFinalDivisorRead","KSFinalDefect","KSFinalDefectValue","KSFinalComplexFrame","KSFinalQuarticRaw","KSFinalSplitFixed","KSFinalTypes","KSFinalFrequency","KSFinalAdSquare","KSFinalDiagonals","KSFinalRates","KSFinalModePair","KSFinalLieSplit","KSFinalLieAxes","KSFinalLieCenter","KSFinalLieClosure","KSFinalTensorSlots","KSFinalTensorAction","KSFinalEveryTensor","KSFinalPolarPacket","KSFinalTensorPair","KSFinalQuarticPeriod","KSFinalComplexTypes","KSFinalQuarticCheck"]
BUDGET=["KSFinalRotations","KSFinalOpenSpan","KSFinalJets","KSFinalTwoLayers","KSFinalFourCoordinates","KSFinalFourPackets","KSFinalReconstruction","KSFinalDomain","KSFinalNormalize","KSFinalMixing","KSFinalExactBudget","KSFinalCommon","KSFinalShort","KSFinalThreeCoordinates","KSFinalSixTests","KSFinalShortEven","KSFinalShortBlind","KSFinalJointDivisor","KSFinalJointHalf","KSFinalDegreeThree","KSFinalCubicPoint","KSFinalBudgetCheck"]
LOW=["KSFinalLSlices","KSFinalLParity","KSFinalLSeparate","KSFinalLRestore","KSFinalLProducts","KSFinalLDerivative","KSFinalLKernel","KSFinalLRational","KSFinalLFrame","KSFinalLResolution","KSFinalLTable","KSFinalLChange","KSFinalLSpin","KSFinalLVolume","KSFinalLFull","KSFinalLLow","KSFinalLPoint","KSFinalLContrast","KSFinalCrPatterns","KSFinalCrNormal","KSFinalCrAlt","KSFinalCrKernel","KSFinalCrImage","KSFinalCrForward","KSFinalCrJoint","KSFinalCrTarget","KSFinalCrQuotient","KSFinalYKernel","KSFinalYShuffle","KSFinalYLayer","KSFinalYTrace","KSFinalYCollapse","KSFinalYExact","KSFinalYBalance","KSFinalYPeriod","KSFinalYTarget","KSFinalYObservable","KSFinalYWeight","KSFinalYFixed","KSFinalLowCheck"]
MODULES=BASE+EXTRA+SHARP+list(TABLES)+AMBIENT+ONCE+HALF+QUARTIC+BUDGET+LOW
CHECKS={"KSFinalHalfCheck":[226,"1c27c440e2c3dc5efad7a483e34bfd3695e645dff3c51a8785bd3ba069b8514f"],"KSFinalOnceCheck":[114,"2abdf71a7e029105488a7fa59833455de5406b6a937d37cff16b6631bf7515ce"],"KSFinalAmbientCheck":[135,"fb2e4fedaa6186c1f6f30d7554df5b0f1db8c0b0475f83c9278418679c14a901"],"KSFinalSharpCheck":[89,"ca2f839151bba637a9185c52302fae2427e27f056e35da7f9aa8f5cdefbcad86"],"KSFinalCheck":[226,"d3210c49b1b2fd3af101bad740b621e481a0e0d770fa6a26d13c575ea9494ac3"],"KSFinalPowerCheck":[194,"1c7668fb437332e11a74c2870699b94612650c06eff1caa2006c9bcf55d673b2"],"KSFinalQuarticCheck":[239,"cbe9af36eb196c719e8b0e6ff34b638216126cdb1c2b0b4acd3cada7ddc08208"],"KSFinalBudgetCheck":[162,"0f90ec12a4b2782fefbfbe520462ab0ed25529fd630c6402a4202d12aa05c28d"]}
LOWAUDIT=["KSFinal.Low.Ix","KSFinal.Low.slab","KSFinal.Low.slab_val","KSFinal.Low.ext_slab","KSFinal.Low.rev","KSFinal.Low.rev_val","KSFinal.Low.rev_twice","KSFinal.Low.row","KSFinal.Low.slab_row","KSFinal.Low.row_val","KSFinal.Low.rev_rotation","KSFinal.Low.row_swap","KSFinal.Low.row_comm","KSFinal.Low.fixed","KSFinal.Low.symmetric","KSFinal.Low.alternating","KSFinal.Low.even_of_two","KSFinal.Low.odd_of_three","KSFinal.Low.twice","KSFinal.Low.pair_image","KSFinal.Low.square_pair","KSFinal.Low.cube_pair","KSFinal.Low.cube_row","KSFinal.Low.double","KSFinal.Low.slice_vanish","KSFinal.Low.skew_D₂","KSFinal.Low.skew_slab","KSFinal.Low.skew_double","KSFinal.Low.double_symmetric","KSFinal.Low.alternated","KSFinal.Low.alt_val","KSFinal.Low.alt_omega","KSFinal.Low.fixed_coord","KSFinal.Low.double_val","KSFinal.Low.restore","KSFinal.Low.outer","KSFinal.Low.crossed_products","KSFinal.Low.expand_table","KSFinal.Low.projection","KSFinal.Low.pair_factor","KSFinal.Low.factor_mem","KSFinal.Low.common","KSFinal.Low.double_recovery","KSFinal.Low.turn","KSFinal.Low.fixed_iff","KSFinal.Low.product_entry","KSFinal.Low.prod_scale","KSFinal.Low.prod_comm","KSFinal.Low.sym_half","KSFinal.Low.alternating_half","KSFinal.Low.derivative_entry","KSFinal.Low.derivative_half","KSFinal.Low.fixed_half","KSFinal.Low.Real8","KSFinal.Low.lin_norm","KSFinal.Low.nonpos_zero","KSFinal.Low.null_no","KSFinal.Low.B","KSFinal.Low.B_symm","KSFinal.Low.B_axis","KSFinal.Low.B_separates","KSFinal.Low.decompose8","KSFinal.Low.B_formula","KSFinal.Low.B_cast","KSFinal.Low.orthogonal_four","KSFinal.Low.ker_perp","KSFinal.Low.ker_regular","KSFinal.Low.V4","KSFinal.Low.Pair8","KSFinal.Low.Block","KSFinal.Low.Block.w","KSFinal.Low.Block.co","KSFinal.Low.Block.perp","KSFinal.Low.Block.pairing","KSFinal.Low.Block.ker_iff","KSFinal.Low.Block.perp_regular","KSFinal.Low.Block.perp_dim","KSFinal.Low.Block.companion","KSFinal.Low.Adapted","KSFinal.Low.adapted_exists","KSFinal.Low.Adapted.vec","KSFinal.Low.Adapted.w","KSFinal.Low.Adapted.w_ne","KSFinal.Low.Adapted.orthogonal","KSFinal.Low.Adapted.assemble","KSFinal.Low.Adapted.scan","KSFinal.Low.Adapted.scan_assemble","KSFinal.Low.Adapted.resolve","KSFinal.Low.Adapted.coefficients","KSFinal.Low.Adapted.diagonal","KSFinal.Low.Adapted.real_axis","KSFinal.Low.Adapted.real_resolution","KSFinal.Low.Adapted.actual_X","KSFinal.Low.Adapted.actual_Y","KSFinal.Low.Block.letter","KSFinal.Low.Block.blade","KSFinal.Low.Block.pack","KSFinal.Low.Block.letter_chi","KSFinal.Low.Block.skew","KSFinal.Low.Block.square","KSFinal.Low.Block.anti","KSFinal.Low.Block.frame","KSFinal.Low.Block.sym_pack","KSFinal.Low.Block.alt_pack","KSFinal.Low.Adapted.blade_expansion","KSFinal.Low.Adapted.sum_four","KSFinal.Low.Adapted.invariant_pair","KSFinal.Low.Adapted.frame_packet","KSFinal.Low.Adapted.full_packet","KSFinal.Low.Block.g","KSFinal.Low.Block.g_chi","KSFinal.Low.Block.d_axis","KSFinal.Low.Block.d_first","KSFinal.Low.Block.d_last","KSFinal.Low.Block.d_other","KSFinal.Low.Block.pack_fixed","KSFinal.Low.letters4","KSFinal.Low.shuffled","KSFinal.Low.Block.vol","KSFinal.Low.Block.disc","KSFinal.Low.Block.disc_ne","KSFinal.Low.Block.vol_sq","KSFinal.Low.Block.perm_word","KSFinal.Low.Block.vol_anti","KSFinal.Low.Block.vol_compat","KSFinal.Low.Block.vol_fixed","KSFinal.Low.Block.vol_comm","KSFinal.Low.Block.vol_pair","KSFinal.Low.Block.vol_pair_fixed","KSFinal.Low.Block.slab_fixed","KSFinal.Low.Adapted.pX","KSFinal.Low.Adapted.pY","KSFinal.Low.Adapted.spin_sum","KSFinal.Low.Adapted.real_period","KSFinal.Low.Adapted.commuting","KSFinal.Low.Adapted.common_of_spin","KSFinal.Low.Adapted.moving_mem","KSFinal.Low.Adapted.fixed_type","KSFinal.Low.square_mem","KSFinal.Low.low_omega","KSFinal.Low.low_free","KSFinal.Low.common_threshold","KSFinal.Low.one","KSFinal.Low.base_coords","KSFinal.Low.fill","KSFinal.Low.single_dimension","KSFinal.Low.point_low","KSFinal.Low.point_threshold","KSFinal.Low.law","KSFinal.Low.rational","KSFinal.Low.individuallyFree","KSFinal.Low.individually_of_two","KSFinal.Low.sharp_of_all","KSFinal.Low.rational_contrast","KSFinal.Criterion.Mat","KSFinal.Criterion.Op","KSFinal.Criterion.Four","KSFinal.Criterion.sandwich","KSFinal.Criterion.collapse","KSFinal.Criterion.sand_val","KSFinal.Criterion.collapsed","KSFinal.Criterion.primitive","KSFinal.Criterion.free","KSFinal.Criterion.pattern","KSFinal.Criterion.forms","KSFinal.Criterion.stable","KSFinal.Criterion.preserves","KSFinal.Criterion.left","KSFinal.Criterion.right","KSFinal.Criterion.dual_trace","KSFinal.Criterion.invariant","KSFinal.Criterion.reverse","KSFinal.Criterion.trace","KSFinal.Criterion.normal","KSFinal.Criterion.blade","KSFinal.Criterion.skewPart","KSFinal.Criterion.simple","KSFinal.Criterion.switch₁","KSFinal.Criterion.switch₂","KSFinal.Criterion.antisym","KSFinal.Criterion.symPair","KSFinal.Criterion.alt","KSFinal.Criterion.alt_val","KSFinal.Criterion.alt_simple","KSFinal.Criterion.alt_switch₁","KSFinal.Criterion.alt_switch₂","KSFinal.Criterion.alt_square","KSFinal.Criterion.Alt","KSFinal.Criterion.Alt.cycle","KSFinal.Criterion.Alt.anti","KSFinal.Criterion.Alt.sym","KSFinal.Criterion.Alt.value","KSFinal.Criterion.kernel","KSFinal.Criterion.kernel_val","KSFinal.Criterion.unpack","KSFinal.Criterion.unpack_val","KSFinal.Criterion.sand_entry","KSFinal.Criterion.kernel_sandwich","KSFinal.Criterion.kernel_collapse","KSFinal.Criterion.flip_single","KSFinal.Criterion.kernel_reverse","KSFinal.Criterion.contracted_single","KSFinal.Criterion.mask_single","KSFinal.Criterion.kernel_read","KSFinal.Criterion.retraction","KSFinal.Criterion.allowed","KSFinal.Criterion.products","KSFinal.Criterion.skew_mem","KSFinal.Criterion.as_product","KSFinal.Criterion.image_free","KSFinal.Criterion.free_implies_product","KSFinal.Criterion.allowed_add","KSFinal.Criterion.read_linear","KSFinal.Criterion.readMap","KSFinal.Criterion.read_divisor","KSFinal.Criterion.product_free","KSFinal.Criterion.split_law","KSFinal.Criterion.joint","KSFinal.Criterion.horizontal","KSFinal.Criterion.joint_iff","KSFinal.Criterion.horizontal_rev","KSFinal.Criterion.adj_product","KSFinal.Criterion.joint_invariant","KSFinal.Criterion.allowed_iff","KSFinal.Criterion.products_eq","KSFinal.Criterion.maps_eq","KSFinal.Criterion.arbitrary","KSFinal.Criterion.axis_map","KSFinal.Criterion.project_raw","KSFinal.Criterion.raw_alt","KSFinal.Criterion.project_unpack","KSFinal.Criterion.read_projector","KSFinal.Criterion.marker_free","KSFinal.Criterion.omega_from_target","KSFinal.Criterion.observed_alt","KSFinal.Criterion.every_family","KSFinal.Criterion.alternating","KSFinal.Criterion.alt_alternating","KSFinal.Criterion.sourceSpace","KSFinal.Criterion.lowerMap","KSFinal.Criterion.raiseMap","KSFinal.Criterion.encode","KSFinal.Criterion.decode","KSFinal.Criterion.splitting","KSFinal.Criterion.preserves_independence","KSFinal.Layer.basisAt","KSFinal.Layer.recombine","KSFinal.Layer.ker_inj","KSFinal.Layer.unit_coeff","KSFinal.Layer.pre_sand","KSFinal.Layer.post_sand","KSFinal.Layer.slots","KSFinal.Layer.all_slots","KSFinal.Layer.exchange₁","KSFinal.Layer.exchange₂","KSFinal.Layer.exchange₃","KSFinal.Layer.exchange_left","KSFinal.Layer.exchange_last","KSFinal.Layer.exchange_middle","KSFinal.Layer.orbit","KSFinal.Layer.permutes","KSFinal.Layer.alt_closed","KSFinal.Layer.linearDepth","KSFinal.Layer.tier","KSFinal.Layer.no_cost","KSFinal.Layer.entry_allow","KSFinal.Layer.decode_slot","KSFinal.Layer.alt_on_orbit","KSFinal.Layer.tier_suffices","KSFinal.Layer.trace_kernel","KSFinal.Layer.symmetric_test","KSFinal.Layer.adj_post","KSFinal.Layer.adj_pre","KSFinal.Layer.post_fixed","KSFinal.Layer.pre_fixed","KSFinal.Layer.sand_flip","KSFinal.Layer.horizontal","KSFinal.Layer.trace_cheap","KSFinal.Layer.pattern_cheap","KSFinal.Layer.collapse_pre","KSFinal.Layer.collapse_post","KSFinal.Layer.pre_pattern","KSFinal.Layer.post_pattern","KSFinal.Layer.unpack_cheap","KSFinal.Layer.one_word","KSFinal.Layer.one_parallel","KSFinal.Layer.one_necessary","KSFinal.Layer.characterisation","KSFinal.Layer.Index","KSFinal.Layer.RealMat","KSFinal.Layer.pair","KSFinal.Layer.trace_pair","KSFinal.Layer.dual","KSFinal.Layer.invariant_pair","KSFinal.Layer.slot","KSFinal.Layer.readSlot","KSFinal.Layer.invariant₄","KSFinal.Layer.pair_add","KSFinal.Layer.slot_one","KSFinal.Layer.slot_two","KSFinal.Layer.balanced","KSFinal.Layer.read_actual","KSFinal.Layer.dual_inv","KSFinal.Layer.horizontal_actual","KSFinal.Layer.passes","KSFinal.Layer.actual_layer","KSFinal.Layer.free_after","KSFinal.Layer.depth","KSFinal.Layer.known","KSFinal.Layer.target_from_read","KSFinal.Layer.projector","KSFinal.Layer.R4","KSFinal.Layer.delta","KSFinal.Layer.inv_iff","KSFinal.Layer.sum4","KSFinal.Layer.join₂","KSFinal.Layer.join₂_delta","KSFinal.Layer.square_delta","KSFinal.Layer.delta_sum","KSFinal.Layer.standard","KSFinal.Layer.skew_derivative","KSFinal.Layer.pair_derivative","KSFinal.Layer.omega_derivative","KSFinal.Layer.chi_derivative","KSFinal.Layer.omega_passes","KSFinal.Layer.raw_passes","KSFinal.Layer.includes_original","KSFinal.Layer.raw_turns","KSFinal.Layer.source_observation"]

def run(cmd, cwd, env):
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt, declared):
    seen=set()
    for name,raw in re.findall(r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(declared),seen^set(declared)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/'PATHS.txt').read_bytes()
    wants = re.findall(r"^  proofChain env \x60\x60([\w.']+) \x60\x60([\w.']+)$",body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 265
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=ROOT.parent.parent/'Lean/.lake/packages')
    ap.add_argument('--table-root',type=Path,default=ROOT.parent.parent)
    args=ap.parse_args()
    packages=args.packages.resolve(strict=True)
    libraries=[]
    for name,rev in PINS.items():
        folder=packages/name
        assert subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()==rev,name
        lib=folder/'.lake/build/lib/lean'
        if not lib.is_dir():
            assert name=='Cli'
            continue
        assert all(not (lib/(m.replace('.','/')+'.olean')).exists() for m in MODULES)
        libraries.append(lib)
    ls={m.stem for m in ROOT.glob('KSFinal*.lean')}
    assert ls == set(LOW), ls ^ set(LOW)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_low_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=(ROOT.parent if name in BASE else ROOT.parent/'Power' if name in EXTRA else
                    ROOT.parent/'Sharp' if name in SHARP else
                    args.table_root/TABLES[name] if name in TABLES else
                    ROOT.parent/'Ambient' if name in AMBIENT else
                    ROOT.parent/'Once' if name in ONCE else
                    ROOT.parent/'Half' if name in HALF else
                    ROOT.parent/'Quartic' if name in QUARTIC else
                    ROOT.parent/'Budget' if name in BUDGET else ROOT)
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalLowCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==LOWAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalLowCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalLowCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
