"""Exact field budgets on simultaneous rational tensors, and a six-axis detector."""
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
MODULES=BASE+EXTRA+SHARP+list(TABLES)+AMBIENT+ONCE+HALF+QUARTIC+BUDGET
CHECKS={"KSFinalHalfCheck":[226,"1c27c440e2c3dc5efad7a483e34bfd3695e645dff3c51a8785bd3ba069b8514f"],"KSFinalOnceCheck":[114,"2abdf71a7e029105488a7fa59833455de5406b6a937d37cff16b6631bf7515ce"],"KSFinalAmbientCheck":[135,"fb2e4fedaa6186c1f6f30d7554df5b0f1db8c0b0475f83c9278418679c14a901"],"KSFinalSharpCheck":[89,"ca2f839151bba637a9185c52302fae2427e27f056e35da7f9aa8f5cdefbcad86"],"KSFinalCheck":[226,"d3210c49b1b2fd3af101bad740b621e481a0e0d770fa6a26d13c575ea9494ac3"],"KSFinalPowerCheck":[194,"1c7668fb437332e11a74c2870699b94612650c06eff1caa2006c9bcf55d673b2"],"KSFinalQuarticCheck":[239,"cbe9af36eb196c719e8b0e6ff34b638216126cdb1c2b0b4acd3cada7ddc08208"]}
BUDGETAUDIT=["KSFinal.Budget.basic","KSFinal.Budget.rotations","KSFinal.Budget.in_rot","KSFinal.Budget.swapped","KSFinal.Budget.br_neg_right","KSFinal.Budget.br_neg_left","KSFinal.Budget.rotationsOn","KSFinal.Budget.in_rot_on","KSFinal.Budget.same_start","KSFinal.Budget.basic_closed","KSFinal.Budget.rotations_on_closed","KSFinal.Budget.rotations_closed","KSFinal.Budget.continuous_form","KSFinal.Budget.attainable","KSFinal.Budget.attainable_closed","KSFinal.Budget.eventual_span","KSFinal.Budget.jet","KSFinal.Budget.jet.position","KSFinal.Budget.jet.direction","KSFinal.Budget.jet.add","KSFinal.Budget.jet.smul","KSFinal.Budget.jet.bracket","KSFinal.Budget.jet.isolate","KSFinal.Budget.X_cross_Y","KSFinal.Budget.left_cross","KSFinal.Budget.bracket_vanish","KSFinal.Budget.twice_left","KSFinal.Budget.recover_pair","KSFinal.Budget.recover_next","KSFinal.Budget.from_two_layers","KSFinal.Budget.enough","KSFinal.Budget.Readings","KSFinal.Budget.Readings.separate","KSFinal.Budget.off_one","KSFinal.Budget.coordinate_data","KSFinal.Budget.readings_exist","KSFinal.Budget.Readings.S","KSFinal.Budget.Readings.T","KSFinal.Budget.Readings.a","KSFinal.Budget.Readings.b","KSFinal.Budget.Readings.c","KSFinal.Budget.Readings.e","KSFinal.Budget.Readings.xcoef","KSFinal.Budget.Readings.ycoef","KSFinal.Budget.Readings.reading","KSFinal.Budget.Readings.reading_rotation","KSFinal.Budget.Readings.by_parts","KSFinal.Budget.Readings.tail","KSFinal.Budget.Readings.continuous_tail","KSFinal.Budget.Readings.ac","KSFinal.Budget.Readings.bc","KSFinal.Budget.Readings.ae","KSFinal.Budget.Readings.be","KSFinal.Budget.Readings.expansion","KSFinal.Budget.Readings.high","KSFinal.Budget.Readings.centre_read","KSFinal.Budget.Readings.continuous_high","KSFinal.Budget.Readings.rest","KSFinal.Budget.Readings.continuous_rest","KSFinal.Budget.Readings.signal_read","KSFinal.Budget.Readings.generated","KSFinal.Budget.Readings.generated_le","KSFinal.Budget.Readings.generated_closed","KSFinal.Budget.Readings.in_generated","KSFinal.Budget.Readings.first_attainable","KSFinal.Budget.Readings.jet_exists","KSFinal.Budget.Readings.all_small","KSFinal.Budget.Bundle","KSFinal.Budget.eval₀","KSFinal.Budget.eval₀_val","KSFinal.Budget.FamilyData","KSFinal.Budget.FamilyData.complete","KSFinal.Budget.FamilyData.all","KSFinal.Budget.FamilyData.all_complete","KSFinal.Budget.Readings.leftVector","KSFinal.Budget.Readings.rightVector","KSFinal.Budget.Readings.rawX","KSFinal.Budget.Readings.rawY","KSFinal.Budget.Readings.denX","KSFinal.Budget.Readings.denY","KSFinal.Budget.Readings.good","KSFinal.Budget.Readings.eventually_good","KSFinal.Budget.Readings.vDot_scaled","KSFinal.Budget.Readings.raw_normX","KSFinal.Budget.Readings.raw_normY","KSFinal.Budget.Readings.raw_perp","KSFinal.Budget.Readings.denX_mem","KSFinal.Budget.Readings.denY_mem","KSFinal.Budget.Readings.frames","KSFinal.Budget.Readings.scaled_period","KSFinal.Budget.Readings.unnormalized","KSFinal.Budget.Readings.left_expansion","KSFinal.Budget.Readings.right_expansion","KSFinal.Budget.Readings.bilinear","KSFinal.Budget.Readings.joint_scalar","KSFinal.Budget.Readings.recover_reading","KSFinal.Budget.Readings.every_tensor","KSFinal.Budget.Readings.punctured","KSFinal.Budget.Readings.family_exists","KSFinal.Budget.FamilyData.conditions","KSFinal.Budget.FamilyData.obstruction","KSFinal.Budget.FamilyData.needed","KSFinal.Budget.fields_all","KSFinal.Budget.fields_complete","KSFinal.Budget.total_degree","KSFinal.Budget.FamilyData.letters","KSFinal.Budget.FamilyData.maps","KSFinal.Budget.FamilyData.products","KSFinal.Budget.FamilyData.basic_le","KSFinal.Budget.FamilyData.common_eq","KSFinal.Budget.FamilyData.each_le","KSFinal.Budget.FamilyData.products_le","KSFinal.Budget.FamilyData.independent_types","KSFinal.Budget.FamilyData.products_eq","KSFinal.Budget.FamilyData.polarized","KSFinal.Budget.FamilyData.all_tests","KSFinal.Budget.short","KSFinal.Budget.shortDec","KSFinal.Budget.short_star","KSFinal.Budget.short_all","KSFinal.Budget.six_layers","KSFinal.Budget.enough₃","KSFinal.Budget.three_readings","KSFinal.Budget.Readings.short_reading","KSFinal.Budget.Readings.six_small","KSFinal.Budget.FamilyData.six","KSFinal.Budget.pair_control","KSFinal.Budget.Readings.six_detect","KSFinal.Budget.six_exists","KSFinal.Budget.usable","KSFinal.Budget.small_letter","KSFinal.Budget.commute_even","KSFinal.Budget.witness","KSFinal.Budget.witness_unit","KSFinal.Budget.FamilyData.short_pair","KSFinal.Budget.reverse_anti","KSFinal.Budget.trace_odd_unit","KSFinal.Budget.trace_blind","KSFinal.Budget.pair_data","KSFinal.Budget.FamilyData.square_in","KSFinal.Budget.FamilyData.shared_read","KSFinal.Budget.FamilyData.one_use","KSFinal.Budget.FamilyData.free_of_divisors","KSFinal.Budget.FamilyData.six_blind","KSFinal.Budget.FamilyData.six_identity","KSFinal.Budget.FamilyData.six_certificate","KSFinal.Budget.FamilyData.six_error","KSFinal.Budget.FamilyData.sharp","KSFinal.Budget.FamilyData.sharp_of_six","KSFinal.Budget.three_enough","KSFinal.Budget.three_not_four","KSFinal.Budget.cube_not_rat","KSFinal.Budget.simple_cube","KSFinal.Budget.cube_exists","KSFinal.Budget.rationals_three","KSFinal.Budget.rationals_four","KSFinal.Budget.one_index","KSFinal.Budget.singleton_maps","KSFinal.Budget.singleton_products","KSFinal.Budget.cubicPeriod","KSFinal.Budget.single_cubic","KSFinal.Budget.genuine_cubic"]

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
    assert len(set(wants)) == len(wants) == 154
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
    assert ls == set(BUDGET), ls ^ set(BUDGET)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_budget_') as tmp:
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
                    ROOT.parent/'Quartic' if name in QUARTIC else ROOT)
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalBudgetCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==BUDGETAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalBudgetCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalBudgetCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
