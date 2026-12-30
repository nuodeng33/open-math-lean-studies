"""Replay the local Koszul and filtered descent proofs in a clean directory."""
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
MODULES=["KSFullLines","KSFullLocalArrows","KSFullSixPaths","KSFullKoszul","KSFullKoszulPair","KSFullRegular","KSFullResolve","KSFullMiddle","KSFullCoordinates","KSFullLocalProducts","KSFullHom","KSFullHomAction","KSFullFree","KSFullCoefficient","KSFullNormalChart","KSFullClosedArrows","KSFullYoneda","KSFullInvolution","KSFullCrossing","KSFullResidue","KSFullDegree","KSFullAtlas","KSFullDescent","KSFullQuotient","KSFullRestriction","KSFullEntry","KSFullContact","KSFullCover","KSFullGlue","KSFullLifting","KSFullPairLift","KSFullWitnesses","KSFullNerve","KSFullVertical","KSFullCech","KSFullRepeated","KSFullAffine","KSFullLocalEndpoint","KSFullDualRow","KSFullDual","KSFullOuter","KSFullChains","KSFullNull","KSFullLegs","KSFullLocalAudit"]
AUDITED=["KSLocal.Chart.h₁","KSLocal.Chart.h₂","KSLocal.Chart.h₃","KSLocal.Chart.h₄","KSLocal.Chart.changeBack","KSLocal.Chart.changeOver","KSLocal.Chart.parameterizes","KSLocal.Chart.bothTables","KSLocal.Chart.identifies","KSLocal.Chart.coordinates","KSLocal.mixed","KSLocal.initial","KSLocal.finalPair","KSLocal.cap₂_sub","KSLocal.cap₃_sub","KSLocal.cap₂_add","KSLocal.cap₃_add","KSLocal.cup₁_neg","KSLocal.cup₄_neg","KSLocal.last_sub","KSLocal.low","KSLocal.center","KSLocal.high","KSLocal.localSquare","KSLocal.unitEntries","KSKoszul.differential","KSKoszul.restrictClosed","KSKoszul.gysinClosed","KSKoszul.plusD","KSKoszul.minusD","KSKoszul.scaleD","KSKoszul.syzygy","KSKoszul.normal","KSKoszul.quotient","KSKoszul.productSquare","KSKoszul.productAdd","KSKoszul.productSub","KSKoszul.badd","KSKoszul.bsub","KSKoszul.bscale","KSKoszul.bneg","KSKoszul.forgetGChain","KSKoszul.forgetFChain","KSKoszul.addGChain","KSKoszul.addFChain","KSKoszul.forgetBoth","KSKoszul.addBoth","KSKoszul.zeroIdeal","KSKoszul.ideal_add","KSKoszul.ideal_sub","KSKoszul.ideal_scale","KSKoszul.Dideal","KSKoszul.Dzero","KSKoszul.Dneg","KSKoszul.coboundary","KSKoszul.relative","KSKoszul.clearTop","KSKoszul.clearMid","KSKoszul.lastLayer","KSKoszul.fromCycle","KSKoszul.residue","KSKoszul.topClosed","KSKoszul.symbolEq","KSKoszul.topInjective","KSKoszul.middleQuotient","KSKoszul.compare","KSKoszul.composition","KSKoszul.linearReg","KSKoszul.residueX","KSKoszul.retract","KSKoszul.ker_restrict","KSKoszul.secondRestrict","KSKoszul.polynomialSequence","KSKoszul.actualResolution","KSLocal.path_unit","KSLocal.routes","KSLocal.equalRoutes","KSLocal.localResidue","KSLocal.nonzeroOverChart","KSKoszul.parity2","KSKoszul.parityAdd","KSKoszul.parityScale","KSKoszul.parityD","KSKoszul.roundTrip","KSKoszul.roundOther","KSKoszul.restoreAdd","KSKoszul.zeroDualize","KSKoszul.matching","KSKoszul.homSquare","KSKoszul.restoredSlot","KSKoszul.dualSlot","KSKoszul.restoreChain","KSKoszul.homNormal","KSKoszul.homResidue","KSKoszul.axisValue","KSKoszul.linearColumns","KSKoszul.paritySub","KSKoszul.actionDifferential","KSKoszul.columnsLin","KSKoszul.slotAction","KSKoszul.concentrated","KSKoszul.ideal_linear","KSKoszul.coordinateIdeal","KSKoszul.sequencePi","KSKoszul.sequenceBack","KSKoszul.sequenceFree","KSKoszul.readBlock","KSKoszul.viewAssemble","KSKoszul.assembleView","KSKoszul.runZero","KSKoszul.actionsAdd","KSKoszul.actionsSlot","KSKoszul.actionsDifferential","KSLocal.Chart.backwards","KSLocal.Chart.forwards","KSLocal.Chart.atZero","KSLocal.Chart.transverseCoordinates","KSKoszul.commuteD","KSKoszul.actNeg","KSKoszul.actBottom","KSKoszul.unitArrow","KSKoszul.upperArrow","KSKoszul.outgoingG","KSKoszul.outgoingF","KSKoszul.incomingG","KSKoszul.incomingF","KSKoszul.outerStart","KSKoszul.outerEnd","KSKoszul.allBoundaries","KSKoszul.allClasses","KSKoszul.middleNonzero","KSKoszul.localCrossing","KSLocal.capLeft","KSLocal.capRight","KSLocal.Reflection.inverse","KSLocal.Reflection.cross₁₂","KSLocal.Reflection.cross₁₃","KSLocal.Reflection.cross₄₂","KSLocal.Reflection.cross₄₃","KSLocal.Reflection.atSource","KSLocal.Reflection.atTarget","KSLocal.Reflection.agree","KSLocal.Reflection.hitsOne","KSLocal.Reflection.summandsDifferential","KSLocal.Reflection.signedZero","KSLocal.Reflection.nonzero","KSKoszul.combinedSub","KSKoszul.combinedAdd","KSKoszul.combinedZero","KSKoszul.productImage","KSKoszul.measured","KSKoszul.measuredHom","KSKoszul.exactBySupport","KSKoszul.lowerExact","KSKoszul.compareLifts","KSKoszul.ofPart","KSKoszul.Pure.vanish","KSKoszul.Pure.sub","KSKoszul.noInitial","KSKoszul.row₀","KSKoszul.row₁","KSKoszul.row₂","KSKoszul.row₃","KSKoszul.upOne","KSKoszul.liftDegree","KSKoszul.liftLower","KSKoszul.firstInjective","KSKoszul.Atlas.selfOne","KSKoszul.Atlas.otherOne","KSKoszul.Atlas.aboveOne","KSKoszul.Atlas.oneHom","KSKoszul.Atlas.rowHom","KSKoszul.Atlas.vanished","KSKoszul.Atlas.homSub","KSKoszul.Atlas.homAdd","KSKoszul.Atlas.homZero","KSKoszul.Atlas.initialVertical","KSKoszul.Descent.aboveD","KSKoszul.Descent.classZero","KSKoszul.Descent.slice","KSKoszul.Descent.last","KSKoszul.Descent.correct","KSKoszul.Descent.detect","KSKoszul.Descent.lower","KSKoszul.combinedMap","KSKoszul.combinedApplied","KSKoszul.combinedFree","KSKoszul.combinedPi","KSKoszul.combinedMatrix","KSKoszul.Support.matrixZero","KSKoszul.Support.matrixOne","KSKoszul.Support.maps","KSKoszul.Support.values","KSKoszul.Support.tensors","KSKoszul.pullVariable","KSKoszul.pullDifference","KSKoszul.pullZero","KSKoszul.spectator","KSLocal.Reflection.sourceFormula","KSLocal.Reflection.sourceEq","KSLocal.Reflection.targetFormula","KSLocal.Reflection.targetEq","KSLocal.Reflection.sourceChains","KSLocal.Reflection.targetChains","KSLocal.Reflection.unitVia","KSLocal.Reflection.unitSource","KSLocal.Reflection.mixedEqual","KSLocal.Reflection.mixedNonzero","KSLocal.Reflection.sourceEqual","KSLocal.Reflection.sourceNonzero","KSLocal.Reflection.targetEqual","KSLocal.Reflection.targetNonzero","KSKoszul.Descent.equalClasses","KSKoszul.Descent.nonzeroClasses","KSLocal.Cover.mixed","KSLocal.Cover.source","KSLocal.Cover.target","KSKoszul.Descent.levelOne","KSKoszul.Descent.necessary","KSKoszul.Descent.degreeFive","KSKoszul.Descent.fill","KSKoszul.Descent.fillTo","KSKoszul.Descent.extend","KSKoszul.Pure.add","KSKoszul.closedLast","KSKoszul.endSlot","KSKoszul.Atlas.initialHom","KSKoszul.Descent.changeLift","KSKoszul.Descent.sameClassExists","KSKoszul.Descent.initialPair","KSLocal.Cover.mixedWitnesses","KSLocal.Cover.sourceWitnesses","KSLocal.Cover.targetWitnesses","KSKoszul.Nerve.opposite","KSKoszul.Nerve.succ","KSKoszul.Nerve.applySlice","KSKoszul.Nerve.sumOpposite","KSKoszul.Nerve.pairCancel","KSKoszul.Nerve.pairZero","KSKoszul.Atlas.signAdd","KSKoszul.Atlas.twice","KSKoszul.Atlas.signPure","KSKoszul.Atlas.parts","KSKoszul.Atlas.verticalAdd","KSKoszul.Atlas.verticalNeg","KSKoszul.Atlas.verticalSign","KSKoszul.Atlas.singleUp","KSKoszul.Atlas.asSingle","KSKoszul.Nerve.withSign","KSKoszul.Nerve.signedFace","KSKoszul.Nerve.sliceChain","KSKoszul.Atlas.singleZero","KSKoszul.Atlas.signZero","KSKoszul.Atlas.vSquare","KSKoszul.Atlas.vPlus","KSKoszul.Nerve.preservation","KSKoszul.Nerve.deltaDeg","KSKoszul.Nerve.deltaSq","KSKoszul.Nerve.deltaAnti","KSKoszul.Nerve.deltaAdd","KSKoszul.Nerve.totalSq","KSKoszul.Nerve.firstOverlap","KSKoszul.Nerve.compatibility","KSKoszul.Nerve.localToCech","KSKoszul.dropDrop","KSKoszul.repetitionTest","KSKoszul.variedZero","KSKoszul.variedDifference","KSKoszul.repeatedPair","KSLocal.Reflection.viaOutside","KSLocal.Reflection.startOutside","KSLocal.Reflection.endOutside","KSLocal.Reflection.allEight","KSKoszul.reverseBack","KSKoszul.backReverse","KSKoszul.reversedD","KSKoszul.reversedSub","KSKoszul.reversedNeg","KSKoszul.reversedParity","KSKoszul.reversedScale","KSKoszul.testNeg","KSKoszul.testNegArg","KSKoszul.testSub","KSKoszul.testPlusArg","KSKoszul.testSubArg","KSKoszul.testScale","KSKoszul.testParity","KSKoszul.testDualD","KSKoszul.uninnerInner","KSKoszul.innerUninner","KSKoszul.signMinus","KSKoszul.innerD","KSKoszul.unwholeWhole","KSKoszul.wholeUnwhole","KSKoszul.wholeD","KSKoszul.compositionD","KSKoszul.pureOutLast","KSKoszul.pureOutAct","KSKoszul.deltaExpansion","KSKoszul.unpackAction","KSKoszul.actionUnpack","KSKoszul.sourceViewMap","KSKoszul.sourceMapView","KSKoszul.sourceD","KSKoszul.sourceLast","KSKoszul.targetViewMap","KSKoszul.targetMapView","KSKoszul.targetD","KSKoszul.targetLast","KSKoszul.middleViewMap","KSKoszul.middleMapView","KSKoszul.middleD","KSKoszul.middleLast","KSLocal.Reflection.startClosed","KSLocal.Reflection.endClosed","KSLocal.Reflection.startComposition","KSLocal.Reflection.mixedComposition","KSLocal.Reflection.endComposition","KSLocal.Reflection.identities","KSKoszul.nullCombined","KSKoszul.Dpair","KSKoszul.flat","KSKoszul.complexFlat","KSLocal.Reflection.legsBefore","KSLocal.Reflection.legsAfter","KSLocal.Reflection.affineLegs"]

def run(cmd, cwd, env):
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt):
    seen=set()
    for name,raw in re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(AUDITED),seen^set(AUDITED)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/'PATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 121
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
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = ROOT
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullLocalAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        active=set()
        remain=['KSFullLocalAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullLocalAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullLocalAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
