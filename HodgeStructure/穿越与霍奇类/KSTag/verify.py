"""Identify all W613 geometric components and incidence with KSTower labels."""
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
MODULES=["NineEdges","NineCuts","NineData","NineMinor","NineCompute","NineLift","NineProbe","NineSpin","NineMark","KSFullRows","KSFullGauss","KSFullM0","KSFullM1","KSFullM2","KSFullM3","KSFullY0","KSFullY1","KSFullY2","KSFullY3","KSFullX0","KSFullX1","KSFullX2","KSFullX3","KSFullMoment","KSFullPolar","KSFullSix","KSFullCross","KSFullInf","KSFullSigned","KSFullColumns","KSFullClosure","KSFullSpin","KSFullBorder","KSFullMinor","KSFullSlot","KSFullSlots","KSFullOdd","KSFullRead","KSFullTransform","KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullAxes","KSFullRational","KSFullDecode","KSFullFrame","KSFullSplit","KSFullAxisSpin","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullExtension","KSFullPeriodV","KSFullReflection","KSFullOrbit","KSFullDense","KSFullCovariant","KSFullConformal","KSFullRationalMove","KSFullReach","KSFullThreePlane","KSFullNormals","KSFullOriented","KSFullTurns","KSFullAnchor","KSFullEnergy","KSFullDefect","KSFullCharge","KSFullMetric","KSFullIntegral","KSFullTransport","KSFullCalibrate","KSFullVolume","KSFullOrientMetric","KSFullUnit","KSFullPositive","KSFullMetricOpen","KSFullFredholm","KSFullTriangular","KSFullGauge","KSFullStages","KSFullTravel","KSFullOpen","KSFullSandwich","KSFullPolarized","KSFullPullPolar","KSFullMarked","KSFullPower","KSFullDenom","KSFullAdditive","KSFullComplex","KSFullLattice","KSFullCharts","KSFullLie","KSFullMorph","KSFullIsogeny","KSFullRiemann","KSFullThetaSquare","KSFullThetaObstruction","KSFullThetaSeed","KSFullThetaPeriod","KSFullThetaDeck","KSFullThetaTrace","KSFullThetaSimple","KSFullThetaHom","KSFullThetaIndex","KSFullThetaCoordinates","KSFullThetaLink","KSFullThetaAtlas","KSFullThetaBundle","KSFullThetaLift","KSFullThetaGaussian","KSFullThetaDouble","KSFullThetaTwist","KSFullThetaTwistedBundle","KSFullThetaDivisor","KSFullThetaIsogeny","KSFullThetaDegree","KSFullThetaMirror","KSFullThetaReverse","KSFullThetaOffset","KSFullThetaAction","KSFullThetaChartHom","KSFullThetaSection","KSFullThetaEnd","KSFullThetaAll","KSFullSigmaProduct","KSFullSigmaZeros","KSFullSigmaLift","KSFullSigmaRemove","KSFullSigmaDegree","KSFullSigmaPositive","KSFullSigmaLine","KSFullSigmaBiadd","KSFullSigmaPair","KSFullSigmaScale","KSFullSigmaVector","KSFullSigmaReject","KSFullSigmaTranslate","KSFullSigmaOrbit","KSFullSigmaSlope","KSFullSigmaAdjoint","KSFullSigmaTwist","KSFullSigmaSubgroup","KSFullSigmaInvariant","KSFullSigmaIntersection","KSFullSigmaFull","KSFullOuterDual","KSFullOuterTensor","KSFullOuterSlots","KSFullOuterSlice","KSFullOuterScalar","KSFullOuterEnd","KSFullOuterRows","KSFullOuterIndependent","KSFullOuterAmbient","KSFullOuterSupport","KSFullOuterAffine","KSFullOuterTable","KSFullOuterPairs","KSFullOuterChart","KSFullOuterPeriodic","KSFullOuterBundle","KSFullOuterLift","KSFullOuterTrue","KSFullOuterLive","KSFullOuterLeaf","KSFullOuterLevel","KSFullOuterConnected","KSFullOuterFinal","KSFullHeightLine","KSFullHeightProduct","KSFullHeightTriangular","KSFullHeightRows","KSFullHeightWeights","KSFullHeightColumn","KSFullHeightFilter","KSFullHeightMarks","KSFullHeightCarrier","KSFullHeightLinear","KSFullHeightMaps","KSFullHeightHolomorphic","KSFullHeightGeo","KSFullHeightAxis","KSFullHeightIdentify","KSFullHeightActual","KSFullHeightCompare","KSFullHeightWitness","KSFullTwoDiff","KSFullBlocks","KSFullFiltered","KSFullIdempotents","KSFullComposition","KSFullCorrect","KSFullFiniteMC","KSFullGridSigns","KSFullGridProducts","KSFullIntegrate","KSFullGreen","KSFullLabels","KSFullStrict","KSFullBranches","KSFullTower","KSFullMultiplicity","KSFullEuler","KSFullRank","KSFullTagTorsion","KSFullTagExtra","KSFullTagGroup","KSFullTagShapes","KSFullTagLevel","KSFullTagCover","KSFullTagState","KSFullTagSplit","KSFullTagLeaves","KSFullTagComponents","KSFullTagRelations","KSFullTagIncidence","KSFullTagSlope","KSFullTagCombine","KSFullTagAudit"]
AUDITED=["KSTag.double","KSTag.halfInj","KSTag.twiceEqual","KSTag.reduced","KSTag.even","KSTag.same","KSTag.onto","KSTag.labelInjective","KSTag.labelKernel","KSTag.labelRange","KSTag.centerEq","KSTag.middleEq","KSTag.middleInj","KSTag.middleAll","KSTag.readBoth","KSTag.bothInjective","KSTag.bothRange","KSTag.recovery","KSTag.retract","KSTag.normalized","KSTag.subtract","KSTag.mapped","KSTag.sectionMap","KSTag.sectionZero","KSTag.firstFormula","KSTag.secondFormula","KSTag.covers","KSTag.firstRow","KSTag.secondRow","KSTag.drawn","KSTag.stampInj","KSTag.stampFixed","KSTag.sifts","KSTag.lowerTest","KSTag.atLevel","KSTag.recoverZero","KSTag.noDelta","KSTag.liftMembership","KSTag.inView","KSTag.correction","KSTag.onLeaf","KSTag.exactView","KSTag.regionInj","KSTag.atOrigin","KSTag.sameRegion","KSTag.isRegion","KSTag.setUnion","KSTag.ext","KSTag.readL","KSTag.readR","KSTag.pull","KSTag.paired","KSTag.levels","KSTag.asLeaf","KSTag.componentPair","KSTag.contains","KSTag.unique","KSTag.exclusive","KSTag.allLevels","KSTag.atBase","KSTag.baseEq","KSTag.baseValid","KSTag.baseSheet","KSTag.indexInj","KSTag.exhausts","KSTag.indexOnto","KSTag.branchSize","KSTag.number","KSTag.uniqueTag","KSTag.baseSide","KSTag.toFirst","KSTag.toSecond","KSTag.singleNesting","KSTag.leftIncidence","KSTag.rightIncidence","KSTag.nesting","KSTag.shared","KSTag.meeting","KSTag.incident","KSTag.incidenceNesting","KSTag.actualClosed","KSTag.actualProper","KSTag.transfer","KSTag.negative","KSTag.identified","KSTag.scalar","KSTag.integral","KSTag.geometry","KSTag.coded","KSTag.halves","KSTag.names","KSTag.both","KSTag.observe","KSTag.stamp","KSTag.view","KSTag.sheet","KSTag.full","KSTag.actual","KSTag.atlas","KSTag.whole","KSTag.graded","KSTag.closed","KSTag.sum"]

def run(cmd, cwd, env):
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


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/'PATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 141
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
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = (args.nine if name.startswith('Nine') else args.packet if name in packet else
                      args.spectral if name in spectral else args.motion if name in motion else args.energy if name in energy else args.torus if name in torus else args.theta if name in theta else args.sigma if name in sigma else args.outer if name in outer else args.height if name in height else args.tower if name in tower else ROOT)
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullTagAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        active=set()
        remain=['KSFullTagAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullTagAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullTagAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
