"""Replay the four-dimensional sharpness examples in a clean directory."""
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
MODULES=["KSFinalExterior","KSFinalScale","KSFinalPeriod","KSFinalParity","KSFinalSpin","KSFinalObserve","KSFinalWords","KSFinalFormula","KSFinalDimension","KSFinalBands","KSFinalFamily","KSFinalSigns","KSFinalCentralizer","KSFinalTrace","KSFinalExtract","KSFinalFilter","KSFinalSpectrum","KSFinalProjector","KSFinalMask","KSFinalAdjoint","KSFinalResponse","KSFinalCup","KSFinalForm","KSFinalOmega","KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullShear","KSFullAmbiguity","KSFullPolarized","KSFullBoundary","KSFullFixed","KSFullCommon","KSFullRisk","KSFullHalf","KSFullSharp","KSFullCriticalAudit"]
AUDITED=["KSSpectrum.poly_cons","KSSpectrum.eval","KSSpectrum.roots_exact","KSSpectrum.separated","KSSpectrum.addJoint","KSSpectrum.subJoint","KSSpectrum.splitAll","KSSpectrum.band_apply","KSSpectrum.spectrum","KSSpectrum.vanish","KSSpectrum.invisible","KSSpectrum.visible","KSSpectrum.isolate","KSSpectrum.normalize_ne","KSSpectrum.transport","KSClifford.System.recoverAxis","KSClifford.System.skewP","KSClifford.System.skewDual","KSClifford.System.adjoint","KSClifford.System.goodE","KSClifford.System.goodAdd","KSClifford.System.goodSub","KSClifford.System.goodSmul","KSClifford.System.goodSum","KSClifford.System.goodSymm","KSClifford.System.traceSymm","KSClifford.System.reflectApply","KSClifford.System.reflectGood","KSClifford.System.reflectTrace","KSClifford.System.involutions","KSClifford.System.commuting","KSClifford.System.trace_axes","KSClifford.System.reflect_axis","KSClifford.System.band_axis","KSClifford.System.band_trace","KSClifford.System.signal_apply","KSClifford.System.signal_axis","KSClifford.System.signal_sq","KSClifford.System.post","KSClifford.System.pre","KSClifford.System.signalSymm","KSClifford.System.preserved","KSClifford.conSquare","KSClifford.conAdd","KSClifford.conScale","KSClifford.System.conOmega","KSClifford.System.formula","KSClifford.System.identity_unscaled","KSClifford.System.projection","KSClifford.System.fixed","KSClifford.System.decoder_range","KSClifford.System.plane_apply","KSClifford.System.liftCompat","KSClifford.System.antiLetters","KSClifford.System.letter_anti","KSClifford.System.clifford","KSClifford.System.vecSquare","KSClifford.System.swap","KSClifford.System.complex","KSClifford.System.dChi","KSClifford.System.dPlane","KSClifford.System.dLetter","KSClifford.System.dPerpendicular","KSClifford.read₂_weight","KSClifford.read₂_invariant","KSClifford.read₂_prod","KSClifford.read₄_square","KSClifford.read₄_linear","KSClifford.read₄_sum","KSClifford.pureLinear","KSClifford.pairZero","KSClifford.pureSquare","KSClifford.System.readPlane","KSClifford.System.readOmega","KSClifford.System.pureChi","KSClifford.System.purePlane","KSClifford.System.weightedPair","KSClifford.System.weightedLink","KSClifford.System.pureOmega","KSShear.validC","KSShear.squares","KSShear.antiXY","KSShear.reverseNeg","KSShear.anti","KSShear.compatible","KSShear.upper","KSShear.lower","KSShear.cup_upper","KSShear.cup_lower","KSShear.constant","KSShear.any_member","KSShear.determines","KSShear.family_injective","KSShear.no_recovery","KSShear.crossTrace","KSShear.traceFour","KSShear.exact_signal","KSShear.read_all","KSShear.arbitrary_value","KSShear.full_ambiguity","KSShear.arbitrary_error","KSShear.unbounded","KSShear.zSquare","KSShear.antiXZ","KSShear.antiYZ","KSShear.zCompat","KSShear.triAnti","KSShear.upperZ","KSShear.lowerZ","KSShear.zUpper","KSShear.zLower","KSShear.tripleOm","KSShear.tripleConstant","KSShear.jSquare","KSShear.positiveMatrix","KSShear.metricEval","KSShear.isPositive","KSShear.adjoint","KSShear.forms","KSShear.forms_constant","KSShear.zTrace","KSShear.triDistinct","KSShear.response","KSShear.allErrors","KSShear.polarizedUnbounded","KSShear.tSquare","KSShear.tAnti","KSShear.tCompat","KSShear.fourAnti","KSShear.periodFixed","KSShear.metricFixed","KSShear.tUpper","KSShear.tLower","KSShear.wedgeCircle","KSShear.sqConstant","KSShear.sqNeg","KSShear.dualConstant","KSShear.omFour","KSShear.packetFour","KSShear.dataFixed","KSShear.fourAdjoint","KSShear.oneView","KSShear.tLinear","KSShear.tScale","KSShear.tSub","KSShear.truthFormula","KSShear.energyT","KSShear.energyDecomp","KSShear.exactRisk","KSShear.sharedZero","KSShear.opposite","KSShear.energyNonneg","KSShear.oppositeEnergy","KSShear.lowerHalf","KSShear.upperHalf","KSShear.exactHalf","KSShear.fixedFrame","KSShear.commonHodge","KSShear.twoTests","KSShear.zeroEnergy","KSShear.rigid","KSShear.hodgeHalf","KSFinal.Family.proj","KSFinal.Family.proj_val","KSFinal.Forms.packet","KSFinal.Forms.generated"]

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
    assert len(set(wants)) == len(wants) == 43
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
    ap.add_argument('--spectral',type=Path,default=ROOT.parent/'KSSpectral')
    ap.add_argument('--power',type=Path)
    ap.add_argument('--final',type=Path,default=ROOT.parent/'KSFinal')
    args=ap.parse_args()
    if args.power is None: args.power=args.final/'Power'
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
        spectral=set(["KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullCoreSpin","KSFullTyped","KSFullHodge"])
        power=set(["KSFinalFilter","KSFinalSpectrum","KSFinalProjector","KSFinalMask","KSFinalAdjoint","KSFinalResponse","KSFinalCup","KSFinalForm","KSFinalOmega"])
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = (args.power if name in power else args.spectral if name in spectral else
                      args.final if name.startswith('KSFinal') else ROOT)
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullCriticalAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        active=set()
        remain=['KSFullCriticalAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullCriticalAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullCriticalAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
