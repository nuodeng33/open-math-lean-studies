"""A common quartic period and separating functional for all positive rational parameters."""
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
MODULES=BASE+EXTRA+SHARP+list(TABLES)+AMBIENT+ONCE+HALF+QUARTIC
CHECKS={"KSFinalHalfCheck":[226,"1c27c440e2c3dc5efad7a483e34bfd3695e645dff3c51a8785bd3ba069b8514f"],"KSFinalOnceCheck":[114,"2abdf71a7e029105488a7fa59833455de5406b6a937d37cff16b6631bf7515ce"],"KSFinalAmbientCheck":[135,"fb2e4fedaa6186c1f6f30d7554df5b0f1db8c0b0475f83c9278418679c14a901"],"KSFinalSharpCheck":[89,"ca2f839151bba637a9185c52302fae2427e27f056e35da7f9aa8f5cdefbcad86"],"KSFinalCheck":[226,"d3210c49b1b2fd3af101bad740b621e481a0e0d770fa6a26d13c575ea9494ac3"],"KSFinalPowerCheck":[194,"1c7668fb437332e11a74c2870699b94612650c06eff1caa2006c9bcf55d673b2"]}
QUARTICAUDIT=["KSFinal.Quartic.s","KSFinal.Quartic.t","KSFinal.Quartic.s_sq","KSFinal.Quartic.t_sq","KSFinal.Quartic.nonSquare","KSFinal.Quartic.independent_s","KSFinal.Quartic.independent_t","KSFinal.Quartic.independent","KSFinal.Quartic.encode","KSFinal.Quartic.encode_val","KSFinal.Quartic.encode_inj","KSFinal.Quartic.times_s","KSFinal.Quartic.times_t","KSFinal.Quartic.rat_mem","KSFinal.Quartic.fieldAlgebra","KSFinal.Quartic.rank_four","KSFinal.Quartic.inv_closed","KSFinal.Quartic.field4","KSFinal.Quartic.field_degree","KSFinal.Quartic.s_mem","KSFinal.Quartic.t_mem","KSFinal.Quartic.Parameters","KSFinal.Quartic.step","KSFinal.Quartic.small_step","KSFinal.Quartic.unit_pair","KSFinal.Quartic.canonical","KSFinal.Quartic.parameters_exist","KSFinal.Quartic.br","KSFinal.Quartic.br_add","KSFinal.Quartic.br_scale","KSFinal.Quartic.br_eq","KSFinal.Quartic.sq_diff","KSFinal.Quartic.sq_plus","KSFinal.Quartic.sq_three","KSFinal.Quartic.hasScale","KSFinal.Quartic.br_bound","KSFinal.Quartic.br_small","KSFinal.Quartic.dominant","KSFinal.Quartic.X","KSFinal.Quartic.Y","KSFinal.Quartic.coordinates","KSFinal.Quartic.frame_norm","KSFinal.Quartic.posA","KSFinal.Quartic.posB","KSFinal.Quartic.U","KSFinal.Quartic.V","KSFinal.Quartic.P","KSFinal.Quartic.firstPart","KSFinal.Quartic.first_expand","KSFinal.Quartic.second_expand","KSFinal.Quartic.join","KSFinal.Quartic.join_times","KSFinal.Quartic.first_join","KSFinal.Quartic.smallPart","KSFinal.Quartic.constantPart","KSFinal.Quartic.moving","KSFinal.Quartic.sidePart","KSFinal.Quartic.C1","KSFinal.Quartic.C2","KSFinal.Quartic.C3","KSFinal.Quartic.frame_expand","KSFinal.Quartic.join_zero","KSFinal.Quartic.join_commutes","KSFinal.Quartic.parts","KSFinal.Quartic.bracket_fixed","KSFinal.Quartic.constant_fixed","KSFinal.Quartic.P_sq","KSFinal.Quartic.hasScale_mul","KSFinal.Quartic.scale_all","KSFinal.Quartic.main_axis","KSFinal.Quartic.diagonal_split","KSFinal.Quartic.get_pair","KSFinal.Quartic.moving_odd","KSFinal.Quartic.side_even","KSFinal.Quartic.all_moving","KSFinal.Quartic.recover_others","KSFinal.Quartic.shared_of_quartic","KSFinal.Quartic.complete","KSFinal.Quartic.one_period","KSFinal.Quartic.cast8","KSFinal.Quartic.real_vector","KSFinal.Quartic.transverse","KSFinal.Quartic.dotS","KSFinal.Quartic.dotS_val","KSFinal.Quartic.dependent","KSFinal.Quartic.rank_obstruction","KSFinal.Quartic.periodLetters","KSFinal.Quartic.periodMaps","KSFinal.Quartic.maps_eq","KSFinal.Quartic.degree_obstruction","KSFinal.Quartic.degree_four","KSFinal.Quartic.individual_risk","KSFinal.Quartic.typeTwo","KSFinal.Quartic.chi_type","KSFinal.Quartic.split_two","KSFinal.Quartic.two_add","KSFinal.Quartic.squares","KSFinal.Quartic.product","KSFinal.Quartic.generatedByTwo","KSFinal.Quartic.square_mem","KSFinal.Quartic.product_mem","KSFinal.Quartic.products_eq","KSFinal.Quartic.Packet","KSFinal.Quartic.read","KSFinal.Quartic.read_linear","KSFinal.Quartic.readMap","KSFinal.Quartic.read_divisor","KSFinal.Quartic.read_products","KSFinal.Quartic.defect","KSFinal.Quartic.testUnit","KSFinal.Quartic.testUnit_val","KSFinal.Quartic.certificate","KSFinal.Quartic.defect_val","KSFinal.Quartic.certificate_val","KSFinal.Quartic.defect_zero","KSFinal.Quartic.certificate_zero","KSFinal.Quartic.table_signal","KSFinal.Quartic.observed_signals","KSFinal.Quartic.defect_observed","KSFinal.Quartic.certificate_observed","KSFinal.Quartic.not_products","KSFinal.Quartic.cx","KSFinal.Quartic.Jc","KSFinal.Quartic.complexMat","KSFinal.Quartic.cx_dot","KSFinal.Quartic.cx_basis","KSFinal.Quartic.cx_scale","KSFinal.Quartic.cx_period","KSFinal.Quartic.complex_weights","KSFinal.Quartic.raw_entry","KSFinal.Quartic.certificate_chi","KSFinal.Quartic.certificate_raw","KSFinal.Quartic.raw_not_products","KSFinal.Quartic.real_entry","KSFinal.Quartic.real_observed","KSFinal.Quartic.separates_period","KSFinal.Quartic.exists_separation","KSFinal.Quartic.split_unique","KSFinal.Quartic.shared_selfadjoint","KSFinal.Quartic.rational_divisors","KSFinal.Quartic.type_scale","KSFinal.Quartic.marked_type","KSFinal.Quartic.type_iff","KSFinal.Quartic.marked_independent","KSFinal.Quartic.Frequency.offset","KSFinal.Quartic.Frequency.offset_val","KSFinal.Quartic.Frequency.separate","KSFinal.Quartic.byAd","KSFinal.Quartic.oscillate","KSFinal.Quartic.osc_val","KSFinal.Quartic.ad_pull","KSFinal.Quartic.osc_pull","KSFinal.Quartic.osc_block","KSFinal.Quartic.osc_pair","KSFinal.Quartic.ia","KSFinal.Quartic.ib","KSFinal.Quartic.col","KSFinal.Quartic.ia_ne_ib","KSFinal.Quartic.ia_ne","KSFinal.Quartic.ib_ne","KSFinal.Quartic.col_separate","KSFinal.Quartic.col_diagonal","KSFinal.Quartic.fst_equal","KSFinal.Quartic.snd_equal","KSFinal.Quartic.col_first","KSFinal.Quartic.col_last","KSFinal.Quartic.size","KSFinal.Quartic.col_square","KSFinal.Quartic.first_size","KSFinal.Quartic.next_size","KSFinal.Quartic.mass","KSFinal.Quartic.rate","KSFinal.Quartic.block","KSFinal.Quartic.rate_zero","KSFinal.Quartic.rate_bound","KSFinal.Quartic.mass_ne","KSFinal.Quartic.rate_pos","KSFinal.Quartic.block_square","KSFinal.Quartic.total","KSFinal.Quartic.block_commute","KSFinal.Quartic.total_commute","KSFinal.Quartic.br_slot","KSFinal.Quartic.mixed","KSFinal.Quartic.br_mixed","KSFinal.Quartic.fAd","KSFinal.Quartic.mean","KSFinal.Quartic.spread","KSFinal.Quartic.mixed_frequencies","KSFinal.Quartic.closed","KSFinal.Quartic.containsParts","KSFinal.Quartic.numerical_gap","KSFinal.Quartic.isolate","KSFinal.Quartic.all_high","KSFinal.Quartic.undo_scale","KSFinal.Quartic.solve_pair","KSFinal.Quartic.leftAxis","KSFinal.Quartic.rightAxis","KSFinal.Quartic.left_sq","KSFinal.Quartic.axes_mixed","KSFinal.Quartic.axis_members","KSFinal.Quartic.double_bracket","KSFinal.Quartic.sum_blocks","KSFinal.Quartic.first_block","KSFinal.Quartic.complete_star","KSFinal.Quartic.star_all","KSFinal.Quartic.lie_generation","KSFinal.Quartic.ArrayT","KSFinal.Quartic.inSlot","KSFinal.Quartic.action","KSFinal.Quartic.slot_add","KSFinal.Quartic.slot_scale","KSFinal.Quartic.slot_same","KSFinal.Quartic.slot_other","KSFinal.Quartic.linearAction","KSFinal.Quartic.linearTensor","KSFinal.Quartic.twice_action","KSFinal.Quartic.action_commutator","KSFinal.Quartic.stabilizer_closed","KSFinal.Quartic.liftArray","KSFinal.Quartic.action_cast","KSFinal.Quartic.quit_rational","KSFinal.Quartic.dot_actual","KSFinal.Quartic.all_actions","KSFinal.Quartic.universal_tensor","KSFinal.Quartic.polarized_certificates","KSFinal.Quartic.asArray","KSFinal.Quartic.tensor_two","KSFinal.Quartic.tensor_two_iff","KSFinal.Quartic.pair_intertwines","KSFinal.Quartic.detectsAll","KSFinal.Quartic.complete_of_all","KSFinal.Quartic.optimal_field","KSFinal.Quartic.single_period","KSFinal.Quartic.complex_base_inj","KSFinal.Quartic.complex_transpose","KSFinal.Quartic.complex_type","KSFinal.Quartic.cx_observation","KSFinal.Quartic.cx_raw","KSFinal.Quartic.typed_separation"]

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
    assert len(set(wants)) == len(wants) == 171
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
    assert ls == set(QUARTIC), ls ^ set(QUARTIC)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_quartic_') as tmp:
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
                    ROOT.parent/'Half' if name in HALF else ROOT)
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalQuarticCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==QUARTICAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalQuarticCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalQuarticCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
