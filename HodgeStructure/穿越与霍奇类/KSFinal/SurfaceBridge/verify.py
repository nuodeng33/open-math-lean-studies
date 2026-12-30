"""All additive real certificates for optimal Fermat surface assembly. P0 and P1."""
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
SURFACEBRIDGE=["KSFinalSbPrice","KSFinalSbClosed","KSFinalSbCapacity","KSFinalSbThreshold","KSFinalSbMenu","KSFinalSbRobust","KSFinalSbInstance","KSFinalSbConclusion","KSFinalSurfaceBridgeCheck"]
FOLDERS={"StructureCompetition.Basic":"book","StructureCompetition.MenuError":"book","StructureCompetition.FiniteCover":"book","StructureCompetition.OpenLocus":"book","StructureCompetition.Components":"book","StructureCompetition.Presentation":"book","StructureCompetition.StableCore.Glaeser":"book","StructureCompetition.NormRobustness":"book","StructureCompetition.StableCore.CoreEquivalence":"book","ChordOrder":"Chord","ChordDigit":"Chord","ChordCentre":"Chord","ChordShift":"Chord","ChordWord":"Chord","ChordErase":"Chord","ChordRead":"Chord","KSFinalDyTaylor":"Dyadic","KSFinalDyErase":"Dyadic","KSFinalDyTree":"Dyadic","KSFinalDyThree":"Dyadic","KSFinalDyUniversal":"Dyadic","KSFinalDyLevels":"Dyadic","KSFinalDyEndpoint":"Dyadic","KSFinalDyBranches":"Dyadic","KSFinalDyEight":"Dyadic","KSFinalDyFirst":"Dyadic","KSFinalDyFour":"Dyadic","KSFinalDyAlphabet":"Dyadic","KSFinalDyAssembly":"Dyadic","KSFinalDyNormal":"Dyadic","KSFinalDyFlat":"Dyadic","KSFinalDySelf":"Dyadic","KSFinalDyShift":"Dyadic","KSFinalDyQuartet":"Dyadic","KSFinalDyRadix":"Dyadic","KSFinalDyAnti":"Dyadic","KSFinalDyFold":"Dyadic","KSFinalDyInject":"Dyadic","KSFinalDyCyclic":"Dyadic","KSFinalDyScan":"Dyadic","KSFinalDySpectrum":"Dyadic","KSFinalDyEnumeration":"Dyadic","KSFinalDyAngle":"Dyadic","KSFinalDyBound":"Dyadic","KSFinalDyHodge":"Dyadic","KSFinalCcCut":"CellCost","KSFinalCcFlux":"CellCost","KSFinalCcPad":"CellCost","KSFinalCcPacket":"CellCost","KSFinalCcTrim":"CellCost","KSFinalCcPlan":"CellCost","KSFinalCcRun":"CellCost","KSFinalCcRealize":"CellCost","KSFinalCcCanonical":"CellCost","KSFinalCcProfile":"CellCost","KSFinalCcMonotone":"CellCost","KSFinalCcSlice":"CellCost","KSFinalCcStep":"CellCost","KSFinalCcLayer":"CellCost","KSFinalCcBoundary":"CellCost","KSFinalCcPeak":"CellCost","KSFinalCcLeaves":"CellCost","KSFinalCcCrown":"CellCost","KSFinalCcCeiling":"CellCost","KSFinalSfParent":"Surface","KSFinalSfGain":"Surface","KSFinalSfClassify":"Surface","KSFinalSfTest":"Surface","KSFinalSfBuild":"Surface","KSFinalSfTransfer":"Surface","KSFinalSfFork":"Surface","KSFinalSfFuse":"Surface","KSFinalSfOrient":"Surface","KSFinalSfPaint":"Surface","KSFinalSfGreedy":"Surface","KSFinalSfWitness":"Surface","KSFinalSfDual":"Surface","KSFinalSfExtremes":"Surface","KSFinalSfIndependent":"Surface","KSFinalSfBatch":"Surface","KSFinalSfChain":"Surface","KSFinalSfRepack":"Surface","KSFinalSfSkip":"Surface","KSFinalSfPrice":"Surface","SupportPlane":"Support","SupportLocus":"Support","SupportMenu":"Support","TurnBook":"Turn","KSFinalSbPrice":"SurfaceBridge","KSFinalSbClosed":"SurfaceBridge","KSFinalSbCapacity":"SurfaceBridge","KSFinalSbThreshold":"SurfaceBridge","KSFinalSbMenu":"SurfaceBridge","KSFinalSbRobust":"SurfaceBridge","KSFinalSbInstance":"SurfaceBridge","KSFinalSbConclusion":"SurfaceBridge","KSFinalSurfaceBridgeCheck":"SurfaceBridge"}
MODULES=list(FOLDERS)
CHECKS={}
SURFACEBRIDGEAUDIT=["KSFinal.SurfaceBridge.Quotes","KSFinal.SurfaceBridge.zeroQuote","KSFinal.SurfaceBridge.inhabited","KSFinal.SurfaceBridge.quote","KSFinal.SurfaceBridge.allowed","KSFinal.SurfaceBridge.point","KSFinal.SurfaceBridge.rest","KSFinal.SurfaceBridge.restore","KSFinal.SurfaceBridge.Data","KSFinal.SurfaceBridge.OK","KSFinal.SurfaceBridge.basis_read","KSFinal.SurfaceBridge.Data.local_minimum","KSFinal.SurfaceBridge.Data.ok_iff","KSFinal.SurfaceBridge.Data.closed","KSFinal.SurfaceBridge.Data.deficit","KSFinal.SurfaceBridge.gap","KSFinal.SurfaceBridge.gap_sum","KSFinal.SurfaceBridge.Data.required","KSFinal.SurfaceBridge.Data.capacity","KSFinal.SurfaceBridge.mix","KSFinal.SurfaceBridge.quote_mix","KSFinal.SurfaceBridge.mix_hit","KSFinal.SurfaceBridge.Data.fit","KSFinal.SurfaceBridge.Data.sharing","KSFinal.SurfaceBridge.Data.half","KSFinal.SurfaceBridge.measured","KSFinal.SurfaceBridge.threshold","KSFinal.SurfaceBridge.Data.required_count","KSFinal.SurfaceBridge.bucket","KSFinal.SurfaceBridge.bucket_le","KSFinal.SurfaceBridge.Data.cover","KSFinal.SurfaceBridge.Data.robust","KSFinal.SurfaceBridge.threshold_zero","KSFinal.SurfaceBridge.threshold_half","KSFinal.SurfaceBridge.Data.zero","KSFinal.SurfaceBridge.Data.pair","KSFinal.SurfaceBridge.Data.gap_one","KSFinal.SurfaceBridge.fee_read","KSFinal.SurfaceBridge.rest_packet","KSFinal.SurfaceBridge.assemble","KSFinal.SurfaceBridge.dyadic_data","KSFinal.SurfaceBridge.dyadic_intrinsic","KSFinal.SurfaceBridge.dyadic_sharing","KSFinal.SurfaceBridge.full_transfer"]

REV='fe18309ba63388af480aa1ebd3190139ce9bdd05'
PREFIX='StructureCompetition/Lean/'
def source(name, repo, sources):
    rel=name.replace('.','/')+'.lean'
    d=FOLDERS[name]
    if d=='book':
        return subprocess.check_output(['git','-C',str(repo),'show',REV+':'+PREFIX+rel])
    if d in ('Chord','Support','Turn'):
        return (sources/d/rel).read_bytes()
    return (ROOT.parent/d/rel).read_bytes()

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
    assert len(set(wants)) == len(wants) == 94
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
    ap.add_argument('--sources',type=Path,default=ROOT.parent.parent)
    ap.add_argument('--repo',type=Path,default=ROOT.parents[2])
    args=ap.parse_args()
    repo=args.repo.resolve(strict=True)
    print('monograph',REV,flush=True)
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
    assert ls == set(SURFACEBRIDGE), ls ^ set(SURFACEBRIDGE)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_surfacebridge_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=source(name,repo,args.sources)
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalSurfaceBridgeCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==SURFACEBRIDGEAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalSurfaceBridgeCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalSurfaceBridgeCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
