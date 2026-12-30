"""Eight-axis one-query recovery, no-improvement certificates, and adaptive test count."""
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
SIGNAL=["KSFinalSCorner","KSFinalSLaw","KSFinalSEquivariant","KSFinalSResidual","KSFinalSReduction","KSFinalSRecover","KSFinalSResolve","KSFinalSScalar","KSFinalSExchange","KSFinalSTransfer","KSFinalSNormal","KSFinalSWitness","KSFinalSThreshold","KSFinalSFour","KSFinalSSlots","KSFinalSDepth","KSFinalSCoordinates","KSFinalSProducts","KSFinalSPorts","KSFinalSNormalize","KSFinalSCells","KSFinalSScalars","KSFinalSMatrix","KSFinalSRealize","KSFinalSDimension","KSFinalSAdaptive","KSFinalSExact","KSFinalGapBound","KSFinalGapSigns","KSFinalGapProjection","KSFinalGapFree","KSFinalGapMass","KSFinalGapRight","KSFinalGapArray","KSFinalGapAverage","KSFinalGapAlt","KSFinalGapKernel","KSFinalGapTwice","KSFinalGapRestore","KSFinalGapMoment","KSFinalGapImages","KSFinalGapPackets","KSFinalSignalCheck"]
MODULES=BASE+EXTRA+SHARP+list(TABLES)+AMBIENT+ONCE+HALF+QUARTIC+BUDGET+LOW+SIGNAL
CHECKS={"KSFinalLowCheck":[329,"be4240d5e453d01e99e052b23459574144b09b16b3cdd45f0426d3948f87459c"],"KSFinalHalfCheck":[226,"1c27c440e2c3dc5efad7a483e34bfd3695e645dff3c51a8785bd3ba069b8514f"],"KSFinalOnceCheck":[114,"2abdf71a7e029105488a7fa59833455de5406b6a937d37cff16b6631bf7515ce"],"KSFinalAmbientCheck":[135,"fb2e4fedaa6186c1f6f30d7554df5b0f1db8c0b0475f83c9278418679c14a901"],"KSFinalSharpCheck":[89,"ca2f839151bba637a9185c52302fae2427e27f056e35da7f9aa8f5cdefbcad86"],"KSFinalCheck":[226,"d3210c49b1b2fd3af101bad740b621e481a0e0d770fa6a26d13c575ea9494ac3"],"KSFinalPowerCheck":[194,"1c7668fb437332e11a74c2870699b94612650c06eff1caa2006c9bcf55d673b2"],"KSFinalQuarticCheck":[239,"cbe9af36eb196c719e8b0e6ff34b638216126cdb1c2b0b4acd3cada7ddc08208"],"KSFinalBudgetCheck":[162,"0f90ec12a4b2782fefbfbe520462ab0ed25529fd630c6402a4202d12aa05c28d"]}
SIGNALAUDIT=["KSFinal.Signal.circuits","KSFinal.Signal.single","KSFinal.Signal.background_le","KSFinal.Signal.single_mem","KSFinal.Signal.sandwich","KSFinal.Signal.middle","KSFinal.Signal.carry","KSFinal.Signal.expand","KSFinal.Signal.invisible","KSFinal.Signal.no_gain","KSFinal.Signal.solve_scalar","KSFinal.Signal.single_of_detected","KSFinal.Signal.alternative","KSFinal.Signal.equivariant","KSFinal.Signal.background_equivariant","KSFinal.Signal.generator_square","KSFinal.Signal.double_ad","KSFinal.Signal.pair_conjugation","KSFinal.Signal.mask_idem","KSFinal.Signal.signs_word","KSFinal.Signal.residual","KSFinal.Signal.odd_zero","KSFinal.Signal.commutes_mask","KSFinal.Signal.reduce","KSFinal.Signal.reduce_value","KSFinal.Signal.reduce_mem","KSFinal.Signal.central_letter","KSFinal.Signal.central_word","KSFinal.Signal.active","KSFinal.Signal.activeDec","KSFinal.Signal.reduce_sign","KSFinal.Signal.reduce_self","KSFinal.Signal.reduce_avg","KSFinal.Signal.line_mask","KSFinal.Signal.self_split","KSFinal.Signal.average_split","KSFinal.Signal.sandwich_avg","KSFinal.Signal.resolution","KSFinal.Signal.resolution_val","KSFinal.Signal.right_mark","KSFinal.Signal.scalar_average","KSFinal.Signal.resolution_word","KSFinal.Signal.resolution_id","KSFinal.Signal.full_corner","KSFinal.Signal.parity","KSFinal.Signal.symmetric_word","KSFinal.Signal.opposite_word","KSFinal.Signal.around","KSFinal.Signal.single_line","KSFinal.Signal.collapse","KSFinal.Signal.eigen_word","KSFinal.Signal.exchange_card","KSFinal.Signal.propagate","KSFinal.Signal.rotate","KSFinal.Signal.rotate_sign","KSFinal.Signal.same_weight","KSFinal.Signal.eigenspace","KSFinal.Signal.two_modes","KSFinal.Signal.normal","KSFinal.Signal.dichotomy","KSFinal.Signal.mixed","KSFinal.Signal.mixed_eq","KSFinal.Signal.mixed_id","KSFinal.Signal.mixed_test","KSFinal.Signal.mixed_background","KSFinal.Signal.mixed_comm","KSFinal.Signal.all_equivariant","KSFinal.Signal.still_blind","KSFinal.Signal.blind_charge","KSFinal.Signal.general","KSFinal.Signal.any_cost","KSFinal.Signal.better","KSFinal.Signal.threshold","KSFinal.Signal.better_of_exact","KSFinal.Signal.threshold_excludes","KSFinal.Signal.half","KSFinal.Signal.paid_one","KSFinal.Signal.sharp_law","KSFinal.Signal.array₄","KSFinal.Signal.act₄","KSFinal.Signal.four_entries","KSFinal.Signal.rational_tensor","KSFinal.Signal.every_pair","KSFinal.Signal.every_pair_axes","KSFinal.Signal.ad","KSFinal.Signal.ad_val","KSFinal.Signal.slot_left","KSFinal.Signal.slot_right","KSFinal.Signal.kernel_ad","KSFinal.Signal.commutator_from_slots","KSFinal.Signal.common_equivariant","KSFinal.Signal.many","KSFinal.Signal.chosen","KSFinal.Signal.observable","KSFinal.Signal.chosen_iff","KSFinal.Signal.chosen_depth","KSFinal.Signal.depth_many","KSFinal.Signal.circuit_law","KSFinal.Signal.selection","KSFinal.Signal.member","KSFinal.Signal.coefficients","KSFinal.Signal.trace_dual","KSFinal.Signal.right_id","KSFinal.Signal.outer_id","KSFinal.Signal.idempotent","KSFinal.Signal.central_value","KSFinal.Signal.value_self","KSFinal.Signal.fixed_iff","KSFinal.Signal.reduced_product","KSFinal.Signal.entrance_same","KSFinal.Signal.entrance_flip","KSFinal.Signal.Port","KSFinal.Signal.eight","KSFinal.Signal.enter","KSFinal.Signal.leave","KSFinal.Signal.ports_free","KSFinal.Signal.port_resolution","KSFinal.Signal.normalized_same","KSFinal.Signal.normalized_other","KSFinal.Signal.port_pair","KSFinal.Signal.enter_right","KSFinal.Signal.leave_left","KSFinal.Signal.cell","KSFinal.Signal.leave_mask","KSFinal.Signal.mask_enter","KSFinal.Signal.cell_reduced","KSFinal.Signal.cell_two","KSFinal.Signal.detect","KSFinal.Signal.cell_unit","KSFinal.Signal.sample","KSFinal.Signal.sample_zero","KSFinal.Signal.sample_one","KSFinal.Signal.first","KSFinal.Signal.second","KSFinal.Signal.gap","KSFinal.Signal.gap_free","KSFinal.Signal.target_scalars","KSFinal.Signal.restriction","KSFinal.Signal.restriction_free","KSFinal.Signal.restriction_trial","KSFinal.Signal.restriction_factor","KSFinal.Signal.restriction_scalars","KSFinal.Signal.gap_eval","KSFinal.Signal.restriction_gap","KSFinal.Signal.Encoding","KSFinal.Signal.encode","KSFinal.Signal.encode_val","KSFinal.Signal.system_adj","KSFinal.Signal.cell_formula","KSFinal.Signal.actual_ports","KSFinal.Signal.zero_test","KSFinal.Signal.read_once","KSFinal.Signal.marked_test","KSFinal.Signal.entry_test","KSFinal.Signal.project_equivariant","KSFinal.Signal.test_equivariant","KSFinal.Signal.construct","KSFinal.Signal.construct_val","KSFinal.Signal.construct_equivariant","KSFinal.Signal.decode_exact","KSFinal.Signal.coordinate_count","KSFinal.Signal.wins","KSFinal.Signal.read_criterion","KSFinal.Signal.zero_fails","KSFinal.Signal.rank_bound","KSFinal.Signal.Tree","KSFinal.Signal.Tree.verdict","KSFinal.Signal.prepend","KSFinal.Signal.silent","KSFinal.Signal.scan","KSFinal.Signal.probe_linear","KSFinal.Signal.decides","KSFinal.Signal.more","KSFinal.Signal.sixty_four","KSFinal.Signal.necessary","KSFinal.Signal.exact_cost","KSFinal.Signal.packet_test","KSFinal.Gap.upper","KSFinal.Gap.forced","KSFinal.Gap.labels","KSFinal.Gap.different","KSFinal.Gap.against_sign","KSFinal.Gap.selfadj","KSFinal.Gap.cubic","KSFinal.Gap.spectral","KSFinal.Gap.plain","KSFinal.Gap.sharedProjection","KSFinal.Gap.plain_val","KSFinal.Gap.shared_val","KSFinal.Gap.plain_keeps","KSFinal.Gap.plain_kills","KSFinal.Gap.center_action","KSFinal.Gap.marked_action","KSFinal.Gap.shared_action","KSFinal.Gap.preserves","KSFinal.Gap.plain_free","KSFinal.Gap.shared_free","KSFinal.Gap.removed","KSFinal.Gap.removable","KSFinal.Gap.indices","KSFinal.Gap.mass","KSFinal.Gap.residue","KSFinal.Gap.mVal","KSFinal.Gap.cVal","KSFinal.Gap.mass_val","KSFinal.Gap.residue_val","KSFinal.Gap.indices_iff","KSFinal.Gap.table","KSFinal.Gap.values","KSFinal.Gap.move","KSFinal.Gap.move_val","KSFinal.Gap.move_twice","KSFinal.Gap.move_comm","KSFinal.Gap.drops","KSFinal.Gap.move_values","KSFinal.Gap.residue_bound","KSFinal.Gap.Arr","KSFinal.Gap.Address","KSFinal.Gap.start","KSFinal.Gap.slot","KSFinal.Gap.slot_val","KSFinal.Gap.slot_one","KSFinal.Gap.slot_square","KSFinal.Gap.slot_pair","KSFinal.Gap.adapted","KSFinal.Gap.adapted_exists","KSFinal.Gap.Perms","KSFinal.Gap.perm","KSFinal.Gap.perm_mul","KSFinal.Gap.perm_one","KSFinal.Gap.perm_slot","KSFinal.Gap.symmetric","KSFinal.Gap.symmetric_val","KSFinal.Gap.invariant","KSFinal.Gap.symmetric_adapted","KSFinal.Gap.pull","KSFinal.Gap.tensorMap","KSFinal.Gap.tensor_inj","KSFinal.Gap.packetEnergy","KSFinal.Gap.packet_val","KSFinal.Gap.transposed","KSFinal.Gap.exchange_first","KSFinal.Gap.exchange_second","KSFinal.Gap.exchange_third","KSFinal.Gap.normalize","KSFinal.Gap.conjugation","KSFinal.Gap.kernel_slot","KSFinal.Gap.form","KSFinal.Gap.form_val","KSFinal.Gap.form_alt","KSFinal.Gap.form_invariant","KSFinal.Gap.row_derivative","KSFinal.Gap.double_derivative","KSFinal.Gap.fixed_packet","KSFinal.Gap.agrees_alt","KSFinal.Gap.double_average","KSFinal.Gap.pair_average","KSFinal.Gap.row_average","KSFinal.Gap.fixed_average","KSFinal.Gap.prescribed","KSFinal.Gap.both","KSFinal.Gap.compatibleSpace","KSFinal.Gap.candidateSpace","KSFinal.Gap.extract","KSFinal.Gap.extract_val","KSFinal.Gap.extraction_alternating","KSFinal.Gap.extraction_free","KSFinal.Gap.inclusion","KSFinal.Gap.extracts","KSFinal.Gap.zero_forces","KSFinal.Gap.forced_space","KSFinal.Gap.mixed_free","KSFinal.Gap.tested","KSFinal.Gap.one_exceptional","KSFinal.Gap.packet_law"]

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
    assert len(set(wants)) == len(wants) == 263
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
    assert ls == set(SIGNAL), ls ^ set(SIGNAL)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_signal_') as tmp:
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
                    ROOT.parent/'Budget' if name in BUDGET else
                    ROOT.parent/'Low' if name in LOW else ROOT)
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalSignalCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==SIGNALAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalSignalCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalSignalCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
