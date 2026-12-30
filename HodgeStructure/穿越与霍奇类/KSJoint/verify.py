"""Check actual source bundles, analytic normal charts and local arrows on the incidence graph."""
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
MODULES=["NineEdges","NineCuts","NineData","NineMinor","NineCompute","NineLift","NineProbe","NineSpin","NineMark","KSFullRows","KSFullGauss","KSFullM0","KSFullM1","KSFullM2","KSFullM3","KSFullY0","KSFullY1","KSFullY2","KSFullY3","KSFullX0","KSFullX1","KSFullX2","KSFullX3","KSFullMoment","KSFullPolar","KSFullSix","KSFullCross","KSFullInf","KSFullSigned","KSFullColumns","KSFullClosure","KSFullSpin","KSFullBorder","KSFullMinor","KSFullSlot","KSFullSlots","KSFullOdd","KSFullRead","KSFullTransform","KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullAxes","KSFullRational","KSFullDecode","KSFullFrame","KSFullSplit","KSFullAxisSpin","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullExtension","KSFullPeriodV","KSFullReflection","KSFullOrbit","KSFullDense","KSFullCovariant","KSFullConformal","KSFullRationalMove","KSFullReach","KSFullThreePlane","KSFullNormals","KSFullOriented","KSFullTurns","KSFullAnchor","KSFullEnergy","KSFullDefect","KSFullCharge","KSFullMetric","KSFullIntegral","KSFullTransport","KSFullCalibrate","KSFullVolume","KSFullOrientMetric","KSFullUnit","KSFullPositive","KSFullMetricOpen","KSFullFredholm","KSFullTriangular","KSFullGauge","KSFullStages","KSFullTravel","KSFullOpen","KSFullSandwich","KSFullPolarized","KSFullPullPolar","KSFullMarked","KSFullPower","KSFullDenom","KSFullAdditive","KSFullComplex","KSFullLattice","KSFullCharts","KSFullLie","KSFullMorph","KSFullIsogeny","KSFullRiemann","KSFullThetaSquare","KSFullThetaObstruction","KSFullThetaSeed","KSFullThetaPeriod","KSFullThetaDeck","KSFullThetaTrace","KSFullThetaSimple","KSFullThetaHom","KSFullThetaIndex","KSFullThetaCoordinates","KSFullThetaLink","KSFullThetaAtlas","KSFullThetaBundle","KSFullThetaLift","KSFullThetaGaussian","KSFullThetaDouble","KSFullThetaTwist","KSFullThetaTwistedBundle","KSFullThetaDivisor","KSFullThetaIsogeny","KSFullThetaDegree","KSFullThetaMirror","KSFullThetaReverse","KSFullThetaOffset","KSFullThetaAction","KSFullThetaChartHom","KSFullThetaSection","KSFullThetaEnd","KSFullThetaAll","KSFullSigmaProduct","KSFullSigmaZeros","KSFullSigmaLift","KSFullSigmaRemove","KSFullSigmaDegree","KSFullSigmaPositive","KSFullSigmaLine","KSFullSigmaBiadd","KSFullSigmaPair","KSFullSigmaScale","KSFullSigmaVector","KSFullSigmaReject","KSFullSigmaTranslate","KSFullSigmaOrbit","KSFullSigmaSlope","KSFullSigmaAdjoint","KSFullSigmaTwist","KSFullSigmaSubgroup","KSFullSigmaInvariant","KSFullSigmaIntersection","KSFullSigmaFull","KSFullOuterDual","KSFullOuterTensor","KSFullOuterSlots","KSFullOuterSlice","KSFullOuterScalar","KSFullOuterEnd","KSFullOuterRows","KSFullOuterIndependent","KSFullOuterAmbient","KSFullOuterSupport","KSFullOuterAffine","KSFullOuterTable","KSFullOuterPairs","KSFullOuterChart","KSFullOuterPeriodic","KSFullOuterBundle","KSFullOuterLift","KSFullOuterTrue","KSFullOuterLive","KSFullOuterLeaf","KSFullOuterLevel","KSFullOuterConnected","KSFullOuterFinal","KSFullHeightLine","KSFullHeightProduct","KSFullHeightTriangular","KSFullHeightRows","KSFullHeightWeights","KSFullHeightColumn","KSFullHeightFilter","KSFullHeightMarks","KSFullHeightCarrier","KSFullHeightLinear","KSFullHeightMaps","KSFullHeightHolomorphic","KSFullHeightGeo","KSFullHeightAxis","KSFullHeightIdentify","KSFullHeightActual","KSFullHeightCompare","KSFullHeightWitness","KSFullTwoDiff","KSFullBlocks","KSFullFiltered","KSFullIdempotents","KSFullComposition","KSFullCorrect","KSFullFiniteMC","KSFullGridSigns","KSFullGridProducts","KSFullIntegrate","KSFullGreen","KSFullLabels","KSFullStrict","KSFullBranches","KSFullTower","KSFullMultiplicity","KSFullEuler","KSFullRank","KSFullTagTorsion","KSFullTagExtra","KSFullTagGroup","KSFullTagShapes","KSFullTagLevel","KSFullTagCover","KSFullTagState","KSFullTagSplit","KSFullTagLeaves","KSFullTagComponents","KSFullTagRelations","KSFullTagIncidence","KSFullTagSlope","KSFullTagCombine","KSFullLines","KSFullLocalArrows","KSFullSixPaths","KSFullKoszul","KSFullKoszulPair","KSFullRegular","KSFullResolve","KSFullMiddle","KSFullCoordinates","KSFullLocalProducts","KSFullHom","KSFullHomAction","KSFullFree","KSFullCoefficient","KSFullNormalChart","KSFullClosedArrows","KSFullYoneda","KSFullInvolution","KSFullCrossing","KSFullResidue","KSFullDegree","KSFullAtlas","KSFullDescent","KSFullQuotient","KSFullRestriction","KSFullEntry","KSFullContact","KSFullCover","KSFullGlue","KSFullLifting","KSFullPairLift","KSFullWitnesses","KSFullNerve","KSFullVertical","KSFullCech","KSFullRepeated","KSFullAffine","KSFullLocalEndpoint","KSFullDualRow","KSFullDual","KSFullOuter","KSFullChains","KSFullNull","KSFullLegs","KSFullVeilCharge","KSFullVeilSlots","KSFullVeilBalance","KSFullVeilWindow","KSFullVeilLinear","KSFullVeilJoint","KSFullVeilCharacter","KSFullVeilAutomorphy","KSFullVeilTensor","KSFullVeilQuotient","KSFullVeilCompare","KSFullVeilAssignments","KSFullGermRegular","KSFullGermDense","KSFullGermIntegral","KSFullGermDivision","KSFullGermRing","KSFullGermPrincipal","KSFullGermRestriction","KSFullGermClasses","KSFullGermLocal","KSFullHolInversion","KSFullHolCoordinate","KSFullHolFibres","KSFullHolGerms","KSFullHolActual","KSFullCovBasis","KSFullCovTensor","KSFullCovEnter","KSFullCovLeave","KSFullCovComposite","KSFullCovTransition","KSFullCovOverlap","KSFullCovDescent","KSFullCovLocal","KSFullCovAnalytic","KSFullCovCharts","KSFullCovNatural","KSFullCovOutput","KSFullPatchSplit","KSFullPatchTransform","KSFullPatchAnalytic","KSFullPatchAtlas","KSFullPatchHyperplanes","KSFullPatchStraight","KSFullPatchResidue","KSFullPatchParameters","KSFullPatchRows","KSFullPatchUniversal","KSFullPatchGauges","KSFullPatchArrows","KSFullPatchComplete","KSFullLiveDual","KSFullLiveMaps","KSFullLiveSides","KSFullLiveMeeting","KSFullLiveGraph","KSFullLiveNegative","KSFullLiveSupport","KSFullJointAudit"]
AUDITED=["KSVeil.phaseExp","KSVeil.phaseZero","KSVeil.phaseNeg","KSVeil.phaseSplit","KSVeil.phaseAdd","KSVeil.onePhase","KSVeil.exchange","KSVeil.turnAdd","KSVeil.turnSub","KSVeil.turnReverse","KSVeil.evaluate_add","KSVeil.evaluate_mul","KSVeil.chart","KSVeil.first","KSVeil.second","KSVeil.single","KSVeil.spectral","KSVeil.atRow","KSVeil.wrapped","KSVeil.stageEq","KSVeil.commonBoth","KSVeil.onTangent","KSVeil.stageTranslate","KSVeil.stageLinear","KSVeil.exactShift","KSVeil.trivialFirst","KSVeil.trivialSecond","KSVeil.readLZ","KSVeil.readRZ","KSVeil.fullGrid","KSVeil.leftEntry","KSVeil.rightEntry","KSVeil.separated","KSVeil.zeroDegree","KSVeil.fullEquality","KSVeil.optical","KSVeil.singleLaw","KSVeil.singleZero","KSVeil.atJoint","KSVeil.jointZero","KSVeil.singleCont","KSVeil.jointCont","KSVeil.expanded","KSVeil.initial","KSVeil.invert","KSVeil.lineTwist","KSVeil.tensorAction","KSVeil.slotFormula","KSVeil.allSlots","KSVeil.chartEquality","KSVeil.ambientFormula","KSVeil.coincides","KSVeil.sameCharts","KSVeil.onGrid","KSVeil.rayDegree","KSVeil.singleBound","KSVeil.uniqueType","KSVeil.uniqueLabel","KSVeil.atlas","KSVeil.rank","KSVeil.assignment","KSVeil.scalar","KSVeil.all","KSVeil.phase","KSVeil.charge","KSVeil.price","KSVeil.combined","KSVeil.exponent","KSVeil.extra","KSVeil.twist","KSVeil.multiplier","KSVeil.layer","KSVeil.full","KSVeil.originalRow","KSVeil.tensorRows","KSVeil.model","KSGerm.chart","KSGerm.global","KSGerm.component","KSGerm.const","KSGerm.add","KSGerm.sub","KSGerm.mul","KSGerm.neg","KSGerm.comp","KSGerm.clipEq","KSGerm.clipAt","KSGerm.off","KSGerm.clipFree","KSGerm.varyLimit","KSGerm.varyOften","KSGerm.nearEqual","KSGerm.complexLinear","KSGerm.extend","KSGerm.regular","KSGerm.cancel","KSGerm.start","KSGerm.finish","KSGerm.origin","KSGerm.smoothPath","KSGerm.derivativePath","KSGerm.small","KSGerm.smoothAt","KSGerm.smoothIntegral","KSGerm.derivative","KSGerm.exactAt","KSGerm.divide","KSGerm.presents","KSGerm.equal","KSGerm.mk_add","KSGerm.mk_mul","KSGerm.mk_sub","KSGerm.mk_neg","KSGerm.mk_one","KSGerm.mk_zero","KSGerm.limit","KSGerm.pull_mk","KSGerm.monic","KSGerm.drop","KSGerm.keep","KSGerm.quotient","KSGerm.cut","KSGerm.regularPair","KSGerm.retract","KSGerm.ker","KSGerm.second","KSGerm.sequence","KSGerm.actual","KSGerm.vanishes","KSGerm.spectator","KSGerm.allIdeal","KSGerm.localNormal","KSGerm.localCoordinates","KSGerm.classes","KSGerm.crossing","KSGerm.fromSource","KSGerm.atTarget","KSGerm.startPair","KSGerm.endPair","KSGerm.allEight","KSGerm.allLegs","KSGerm.good","KSGerm.clip","KSGerm.integral","KSGerm.holomorphic","KSGerm.mk","KSGerm.pull","KSGerm.rho","KSGerm.support","KSGerm.domain","KSHol.reflect","KSHol.changing","KSHol.replace","KSHol.liftAnalytic","KSHol.charge","KSHol.negativeCharge","KSHol.localFrame","KSHol.shiftIdentity","KSHol.twice","KSHol.square","KSHol.bijective","KSHol.near","KSHol.regular","KSHol.smooth","KSHol.pointAnalytic","KSHol.pointEntries","KSHol.pointOrigin","KSHol.realized","KSHol.pointSquare","KSHol.coherence","KSHol.sampleAt","KSHol.all","KSHol.legs","KSHol.lift","KSHol.twistIndex","KSHol.flip","KSHol.iso","KSHol.localOp","KSHol.inputs","KSHol.point","KSHol.germ","KSHol.actual","KSHol.sample","KSHol.source","KSCov.Change.value","KSCov.Change.unit","KSCov.Change.fusion","KSCov.Change.trace","KSCov.Change.split","KSCov.Change.separate","KSCov.tensorSingle","KSCov.linearExt","KSCov.reverse","KSCov.atMeeting","KSCov.inOne","KSCov.inTwo","KSCov.inThree","KSCov.inFour","KSCov.enters","KSCov.starts","KSCov.outOne","KSCov.outTwo","KSCov.outThree","KSCov.outFour","KSCov.leaves","KSCov.ends","KSCov.via","KSCov.source","KSCov.out","KSCov.arrowSelf","KSCov.arrowComp","KSCov.arrowFrame","KSCov.vertical","KSCov.preserves","KSCov.codim","KSCov.moveZero","KSCov.faces","KSCov.raw","KSCov.classOf","KSCov.actualClass","KSCov.mixedClass","KSCov.firstClass","KSCov.finalClass","KSCov.allLifts","KSCov.Coeff.entries","KSCov.Coeff.mulRead","KSCov.Coeff.same","KSCov.Coeff.trivial","KSCov.present","KSCov.cocycle","KSCov.changeLaw","KSCov.self","KSCov.reads","KSCov.actualValue","KSCov.pointCoords","KSCov.changeCoords","KSCov.actualGerm","KSCov.coherence","KSCov.given","KSCov.outputs","KSCov.verified","KSCov.Change.hom","KSCov.Change.cross","KSCov.Change.four","KSCov.replace","KSCov.entry","KSCov.exit","KSCov.full","KSCov.middle","KSCov.target","KSCov.face","KSCov.nerve","KSCov.realized","KSCov.charts","KSCov.constrained","KSCov.inFrame","KSPatch.tupleVec","KSPatch.vecTuple","KSPatch.splitGlue","KSPatch.glueSplit","KSPatch.natural","KSPatch.additive","KSPatch.first","KSPatch.second","KSPatch.onCrossing","KSPatch.unpackPackage","KSPatch.packageUnpack","KSPatch.packageZero","KSPatch.glueZero","KSPatch.companion","KSPatch.left","KSPatch.right","KSPatch.transformZero","KSPatch.oppositeZero","KSPatch.plus","KSPatch.transformChart","KSPatch.codeBack","KSPatch.backCode","KSPatch.backZero","KSPatch.codeZero","KSPatch.complexSplit","KSPatch.complexGlue","KSPatch.complexArrange","KSPatch.complexUnpack","KSPatch.complexTransform","KSPatch.complexInverse","KSPatch.codeAnalytic","KSPatch.reverseAnalytic","KSPatch.centreProj","KSPatch.localCentre","KSPatch.sectionCentre","KSPatch.localAnalytic","KSPatch.sectionAnalytic","KSPatch.onDomain","KSPatch.roundDomain","KSPatch.roundChart","KSPatch.last","KSPatch.constrained","KSPatch.liftNormal","KSPatch.quotientNormal","KSPatch.transformed","KSPatch.descends","KSPatch.criterion","KSPatch.crossing","KSPatch.displace","KSPatch.firstCut","KSPatch.secondCut","KSPatch.nearZero","KSPatch.normalForm","KSPatch.zeroCoords","KSPatch.atom","KSPatch.firstIdeal","KSPatch.secondIdeal","KSPatch.allFour","KSPatch.bothIdeal","KSPatch.sampled","KSPatch.tangent","KSPatch.evaluate","KSPatch.direct","KSPatch.alternate","KSPatch.retained","KSPatch.atPoint","KSPatch.tracksAnalytic","KSPatch.physicalValue","KSPatch.keyExt","KSPatch.given","KSPatch.interpolated","KSPatch.underChange","KSPatch.pairHolds","KSPatch.startHolds","KSPatch.endHolds","KSPatch.valid","KSPatch.physicalMeeting","KSPatch.exitArrows","KSPatch.arrivalArrows","KSPatch.everywhere","KSPatch.chart","KSPatch.all","KSPatch.zeroOnSheets","KSPatch.atOrigin","KSPatch.split","KSPatch.glue","KSPatch.arrange","KSPatch.unpack","KSPatch.transform","KSPatch.code","KSPatch.reverse","KSPatch.sectionAt","KSPatch.firstSheet","KSPatch.secondSheet","KSPatch.physical","KSPatch.sampleKeys","KSPatch.zeroOn","KSPatch.ideals","KSPatch.holds","KSLive.replicate","KSLive.turned","KSLive.dualTest","KSLive.dualClosed","KSLive.reflects","KSLive.inClosed","KSLive.pointClosed","KSLive.bothFirst","KSLive.bothLast","KSLive.front","KSLive.back","KSLive.nested","KSLive.choices","KSLive.centreCheck","KSLive.projects","KSLive.along","KSLive.across","KSLive.equivalent","KSLive.negative","KSLive.assigned","KSLive.incidence","KSLive.cut","KSLive.all","KSLive.visible","KSLive.initial","KSLive.final","KSLive.check","KSLive.witnessed","KSLive.closed","KSLive.describes","KSLive.present","KSLive.attributed","KSLive.respects"]


def wait_ram():
    """Optional single-host scheduling guard. No effect on the files under test."""
    if os.name!='nt' or os.environ.get('KS_WAIT_FOR_RAM')!='1':
        return
    import time, ctypes as c
    class Info(c.Structure):
        _fields_ = [('cb', c.c_uint32)] + [(n,c.c_size_t) for n in
            ('total','limit','peak','phys','free','cache','kernel','paged','unp','page')] + [
            ('handles',c.c_uint32),('procs',c.c_uint32),('threads',c.c_uint32)]
    psapi=c.WinDLL("psapi",use_last_error=True)
    info=Info()
    info.cb=c.sizeof(info)
    while True:
        if not psapi.GetPerformanceInfo(c.byref(info),info.cb):
            raise c.WinError(c.get_last_error())
        if (info.limit-info.total)*info.page>=9*2**30 and info.free*info.page>=6*2**30:
            return
        time.sleep(4)

def run(cmd, cwd, env):
    wait_ram()
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt):
    seen=set()
    for name,raw in re.findall(r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(AUDITED),seen^set(AUDITED)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


CHECKS = {"PATHS-VEIL.txt":107,"PATHS-GERM.txt":78,"PATHS-HOL.txt":58,"PATHS-COV.txt":114,"PATHS-PATCH.txt":146,"PATHS-LIVE.txt":82}

def inspect_paths(dest, env, lean, file, count):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/file).read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == count
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=ROOT.parent/'Lean/.lake/packages')
    ap.add_argument('--nine',type=Path,default=ROOT.parent/'Nine')
    ap.add_argument('--packet',type=Path,default=ROOT.parent/'KSFull')
    ap.add_argument('--spectral',type=Path,default=ROOT.parent/'KSSpectral')
    ap.add_argument('--motion',type=Path,default=ROOT.parent/'KSMotion')
    ap.add_argument('--energy',type=Path,default=ROOT.parent/'KSEnergy')
    ap.add_argument('--torus',type=Path,default=ROOT.parent/'KSTorus')
    ap.add_argument('--theta',type=Path,default=ROOT.parent/'KSTheta')
    ap.add_argument('--sigma',type=Path,default=ROOT.parent/'KSSigma')
    ap.add_argument('--outer',type=Path,default=ROOT.parent/'KSOuter')
    ap.add_argument('--height',type=Path,default=ROOT.parent/'KSHeight')
    ap.add_argument('--tower',type=Path,default=ROOT.parent/'KSTower')
    ap.add_argument('--tag',type=Path,default=ROOT.parent/'KSTag')
    ap.add_argument('--local',type=Path,default=ROOT.parent/'KSLocal')
    args=ap.parse_args()
    # A separate package KSBoundary has a different standalone module of this name.
    polarized = (args.energy / 'KSFullPolarized.lean').read_bytes().replace(b'\r\n', b'\n')
    assert sha256(polarized).hexdigest()=='c1834fbea34f0d8ae1d103cca3d46ca53199a958ed0a1120279f4e05a15fd006', 'Use KSEnergy/KSFullPolarized.lean'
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
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfull_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        packet = set(["KSFullRows","KSFullGauss","KSFullM0","KSFullM1","KSFullM2","KSFullM3","KSFullY0","KSFullY1","KSFullY2","KSFullY3","KSFullX0","KSFullX1","KSFullX2","KSFullX3","KSFullMoment","KSFullPolar","KSFullSix","KSFullCross","KSFullInf","KSFullSigned","KSFullColumns","KSFullClosure","KSFullSpin","KSFullBorder","KSFullMinor","KSFullSlot","KSFullSlots","KSFullOdd","KSFullRead","KSFullTransform"])
        spectral=set(["KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullAxes","KSFullRational","KSFullDecode","KSFullFrame","KSFullSplit","KSFullAxisSpin","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullExtension","KSFullPeriodV"])
        motion = set(["KSFullReflection","KSFullOrbit","KSFullDense","KSFullCovariant","KSFullConformal","KSFullRationalMove","KSFullReach","KSFullThreePlane","KSFullNormals","KSFullOriented","KSFullTurns","KSFullAnchor"])
        energy = set(["KSFullEnergy","KSFullDefect","KSFullCharge","KSFullMetric","KSFullIntegral","KSFullTransport","KSFullCalibrate","KSFullVolume","KSFullOrientMetric","KSFullUnit","KSFullPositive","KSFullMetricOpen","KSFullFredholm","KSFullTriangular","KSFullGauge","KSFullStages","KSFullTravel","KSFullOpen","KSFullSandwich","KSFullPolarized","KSFullPullPolar","KSFullMarked","KSFullPower"])
        torus = set(["KSFullDenom","KSFullAdditive","KSFullComplex","KSFullLattice","KSFullCharts","KSFullLie","KSFullMorph","KSFullIsogeny","KSFullRiemann"])
        theta = set(["KSFullThetaSquare","KSFullThetaObstruction","KSFullThetaSeed","KSFullThetaPeriod","KSFullThetaDeck","KSFullThetaTrace","KSFullThetaSimple","KSFullThetaHom","KSFullThetaIndex","KSFullThetaCoordinates","KSFullThetaLink","KSFullThetaAtlas","KSFullThetaBundle","KSFullThetaLift","KSFullThetaGaussian","KSFullThetaDouble","KSFullThetaTwist","KSFullThetaTwistedBundle","KSFullThetaDivisor","KSFullThetaIsogeny","KSFullThetaDegree","KSFullThetaMirror","KSFullThetaReverse","KSFullThetaOffset","KSFullThetaAction","KSFullThetaChartHom","KSFullThetaSection","KSFullThetaEnd","KSFullThetaAll"])
        sigma = set(["KSFullSigmaProduct","KSFullSigmaZeros","KSFullSigmaLift","KSFullSigmaRemove","KSFullSigmaDegree","KSFullSigmaPositive","KSFullSigmaLine","KSFullSigmaBiadd","KSFullSigmaPair","KSFullSigmaScale","KSFullSigmaVector","KSFullSigmaReject","KSFullSigmaTranslate","KSFullSigmaOrbit","KSFullSigmaSlope","KSFullSigmaAdjoint","KSFullSigmaTwist","KSFullSigmaSubgroup","KSFullSigmaInvariant","KSFullSigmaIntersection","KSFullSigmaFull"])
        outer = set(["KSFullOuterDual","KSFullOuterTensor","KSFullOuterSlots","KSFullOuterSlice","KSFullOuterScalar","KSFullOuterEnd","KSFullOuterRows","KSFullOuterIndependent","KSFullOuterAmbient","KSFullOuterSupport","KSFullOuterAffine","KSFullOuterTable","KSFullOuterPairs","KSFullOuterChart","KSFullOuterPeriodic","KSFullOuterBundle","KSFullOuterLift","KSFullOuterTrue","KSFullOuterLive","KSFullOuterLeaf","KSFullOuterLevel","KSFullOuterConnected","KSFullOuterFinal"])
        height = set(["KSFullHeightLine","KSFullHeightProduct","KSFullHeightTriangular","KSFullHeightRows","KSFullHeightWeights","KSFullHeightColumn","KSFullHeightFilter","KSFullHeightMarks","KSFullHeightCarrier","KSFullHeightLinear","KSFullHeightMaps","KSFullHeightHolomorphic","KSFullHeightGeo","KSFullHeightAxis","KSFullHeightIdentify","KSFullHeightActual","KSFullHeightCompare","KSFullHeightWitness"])
        tower = set(["KSFullTwoDiff","KSFullBlocks","KSFullFiltered","KSFullIdempotents","KSFullComposition","KSFullCorrect","KSFullFiniteMC","KSFullGridSigns","KSFullGridProducts","KSFullIntegrate","KSFullGreen","KSFullLabels","KSFullStrict","KSFullBranches","KSFullTower","KSFullMultiplicity","KSFullEuler","KSFullRank"])
        tag = set(["KSFullTagTorsion","KSFullTagExtra","KSFullTagGroup","KSFullTagShapes","KSFullTagLevel","KSFullTagCover","KSFullTagState","KSFullTagSplit","KSFullTagLeaves","KSFullTagComponents","KSFullTagRelations","KSFullTagIncidence","KSFullTagSlope","KSFullTagCombine"])
        local = set(["KSFullLines","KSFullLocalArrows","KSFullSixPaths","KSFullKoszul","KSFullKoszulPair","KSFullRegular","KSFullResolve","KSFullMiddle","KSFullCoordinates","KSFullLocalProducts","KSFullHom","KSFullHomAction","KSFullFree","KSFullCoefficient","KSFullNormalChart","KSFullClosedArrows","KSFullYoneda","KSFullInvolution","KSFullCrossing","KSFullResidue","KSFullDegree","KSFullAtlas","KSFullDescent","KSFullQuotient","KSFullRestriction","KSFullEntry","KSFullContact","KSFullCover","KSFullGlue","KSFullLifting","KSFullPairLift","KSFullWitnesses","KSFullNerve","KSFullVertical","KSFullCech","KSFullRepeated","KSFullAffine","KSFullLocalEndpoint","KSFullDualRow","KSFullDual","KSFullOuter","KSFullChains","KSFullNull","KSFullLegs"])
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = (args.nine if name.startswith('Nine') else args.packet if name in packet else
                      args.spectral if name in spectral else args.motion if name in motion else args.energy if name in energy else args.torus if name in torus else args.theta if name in theta else args.sigma if name in sigma else args.outer if name in outer else args.height if name in height else args.tower if name in tower else args.tag if name in tag else args.local if name in local else ROOT)
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullJointAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        for file,count in CHECKS.items():
            print(file,flush=True)
            inspect_paths(dest,env,lean,file,count)
        print('Complete proof path audit PASS:',sum(CHECKS.values()),flush=True)
        active=set()
        remain=['KSFullJointAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullJointAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullJointAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
