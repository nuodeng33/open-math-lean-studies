"""Realization of arbitrary finite choices at equal cost, with P0 and P1."""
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
UNIVERSALCOST=["KSFinalUcSpare","KSFinalUcColumn","KSFinalUcEnvelope","KSFinalUcLoad","KSFinalUcRead","KSFinalUcGame","KSFinalUcIntrinsic","KSFinalUcPattern","KSFinalUcOptimal","KSFinalUcOrbit","KSFinalUcComplete","KSFinalUcCircle","KSFinalUcRational","KSFinalUniversalCostCheck"]
FOLDERS={"StructureCompetition.Basic":"book","StructureCompetition.MenuError":"book","StructureCompetition.FiniteCover":"book","StructureCompetition.OpenLocus":"book","StructureCompetition.Components":"book","StructureCompetition.Presentation":"book","StructureCompetition.StableCore.Glaeser":"book","StructureCompetition.NormRobustness":"book","StructureCompetition.StableCore.CoreEquivalence":"book","ChordOrder":"Chord","ChordDigit":"Chord","ChordCentre":"Chord","ChordShift":"Chord","ChordWord":"Chord","ChordErase":"Chord","ChordRead":"Chord","KSFinalDyTaylor":"Dyadic","KSFinalDyErase":"Dyadic","KSFinalDyTree":"Dyadic","KSFinalDyThree":"Dyadic","KSFinalDyUniversal":"Dyadic","KSFinalDyLevels":"Dyadic","KSFinalDyEndpoint":"Dyadic","KSFinalDyBranches":"Dyadic","KSFinalDyEight":"Dyadic","KSFinalDyFirst":"Dyadic","KSFinalDyFour":"Dyadic","KSFinalDyAlphabet":"Dyadic","KSFinalDyAssembly":"Dyadic","KSFinalDyNormal":"Dyadic","KSFinalDyFlat":"Dyadic","KSFinalDySelf":"Dyadic","KSFinalDyShift":"Dyadic","KSFinalDyQuartet":"Dyadic","KSFinalDyRadix":"Dyadic","KSFinalDyAnti":"Dyadic","KSFinalDyFold":"Dyadic","KSFinalDyInject":"Dyadic","KSFinalDyCyclic":"Dyadic","KSFinalDyScan":"Dyadic","KSFinalDySpectrum":"Dyadic","KSFinalDyEnumeration":"Dyadic","KSFinalDyAngle":"Dyadic","KSFinalDyBound":"Dyadic","KSFinalDyHodge":"Dyadic","KSFinalCcCut":"CellCost","KSFinalCcFlux":"CellCost","KSFinalCcPad":"CellCost","KSFinalCcPacket":"CellCost","KSFinalCcTrim":"CellCost","KSFinalCcPlan":"CellCost","KSFinalCcRun":"CellCost","KSFinalCcRealize":"CellCost","KSFinalCcCanonical":"CellCost","KSFinalCcProfile":"CellCost","KSFinalCcMonotone":"CellCost","KSFinalCcSlice":"CellCost","KSFinalCcStep":"CellCost","KSFinalCcLayer":"CellCost","KSFinalCcBoundary":"CellCost","KSFinalCcPeak":"CellCost","KSFinalCcLeaves":"CellCost","KSFinalCcCrown":"CellCost","KSFinalCcCeiling":"CellCost","KSFinalSfParent":"Surface","KSFinalSfGain":"Surface","KSFinalSfClassify":"Surface","KSFinalSfTest":"Surface","KSFinalSfBuild":"Surface","KSFinalSfTransfer":"Surface","KSFinalSfFork":"Surface","KSFinalSfFuse":"Surface","KSFinalSfOrient":"Surface","KSFinalSfPaint":"Surface","KSFinalSfGreedy":"Surface","KSFinalSfWitness":"Surface","KSFinalSfDual":"Surface","KSFinalSfExtremes":"Surface","KSFinalSfIndependent":"Surface","KSFinalSfBatch":"Surface","KSFinalSfChain":"Surface","KSFinalSfRepack":"Surface","KSFinalSfSkip":"Surface","KSFinalSfPrice":"Surface","KSFinalHlRequest":"Helly","KSFinalHlLimit":"Helly","KSFinalHlPropagate":"Helly","KSFinalHlChildren":"Helly","KSFinalHlChoose":"Helly","KSFinalHlGlue":"Helly","KSFinalHlShape":"Helly","KSFinalHlFaces":"Helly","KSFinalHlOptimal":"Helly","KSFinalHlRestriction":"Helly","KSFinalHlRoad":"Helly","KSFinalHlColor":"Helly","KSFinalHlQuad":"Helly","KSFinalHlRegroup":"Helly","KSFinalHlExact":"Helly","SupportPlane":"Support","SupportLocus":"Support","SupportMenu":"Support","TurnBook":"Turn","KSFinalSbPrice":"SurfaceBridge","KSFinalSbClosed":"SurfaceBridge","KSFinalSbCapacity":"SurfaceBridge","KSFinalSbThreshold":"SurfaceBridge","KSFinalSbMenu":"SurfaceBridge","KSFinalSbRobust":"SurfaceBridge","KSFinalSbInstance":"SurfaceBridge","KSFinalSbConclusion":"SurfaceBridge","KSFinalRnBatch":"Rounding","KSFinalRnExact":"Rounding","KSFinalRnSharp":"Rounding","KSFinalRnMenu":"Rounding","KSFinalRnCritical":"Rounding","KSFinalUcSpare":"UniversalCost","KSFinalUcColumn":"UniversalCost","KSFinalUcEnvelope":"UniversalCost","KSFinalUcLoad":"UniversalCost","KSFinalUcRead":"UniversalCost","KSFinalUcGame":"UniversalCost","KSFinalUcIntrinsic":"UniversalCost","KSFinalUcPattern":"UniversalCost","KSFinalUcOptimal":"UniversalCost","KSFinalUcOrbit":"UniversalCost","KSFinalUcComplete":"UniversalCost","KSFinalUcCircle":"UniversalCost","KSFinalUcRational":"UniversalCost","KSFinalUniversalCostCheck":"UniversalCost"}
MODULES=list(FOLDERS)
CHECKS={}
UNIVERSALCOSTAUDIT=["KSFinal.UniversalCost.extra","KSFinal.UniversalCost.anchor","KSFinal.UniversalCost.extra_index","KSFinal.UniversalCost.anchor_size","KSFinal.UniversalCost.anchor_build","KSFinal.UniversalCost.extend","KSFinal.UniversalCost.shade_zero_one","KSFinal.UniversalCost.valid","KSFinal.UniversalCost.anchor_pay","KSFinal.UniversalCost.extend_spot","KSFinal.UniversalCost.extend_piece","KSFinal.UniversalCost.label","KSFinal.UniversalCost.label_anchor","KSFinal.UniversalCost.label_entry","KSFinal.UniversalCost.Mix","KSFinal.UniversalCost.pointMass","KSFinal.UniversalCost.loss","KSFinal.UniversalCost.loss_single","KSFinal.UniversalCost.weighted","KSFinal.UniversalCost.weighted_entry","KSFinal.UniversalCost.weighted_anchor","KSFinal.UniversalCost.shortfall","KSFinal.UniversalCost.shortfall_nonneg","KSFinal.UniversalCost.shortfall_one","KSFinal.UniversalCost.normalized","KSFinal.UniversalCost.dominates","KSFinal.UniversalCost.total","KSFinal.UniversalCost.target","KSFinal.UniversalCost.size","KSFinal.UniversalCost.price","KSFinal.UniversalCost.loaded","KSFinal.UniversalCost.lengthRead","KSFinal.UniversalCost.lengths","KSFinal.UniversalCost.projection","KSFinal.UniversalCost.envelope","KSFinal.UniversalCost.charged","KSFinal.UniversalCost.attain","KSFinal.UniversalCost.no_loss","KSFinal.UniversalCost.some_column","KSFinal.UniversalCost.active","KSFinal.UniversalCost.discounted","KSFinal.UniversalCost.physical","KSFinal.UniversalCost.mixed","KSFinal.UniversalCost.pure","KSFinal.UniversalCost.simultaneous","KSFinal.UniversalCost.common","KSFinal.UniversalCost.pass","KSFinal.UniversalCost.cover_game","KSFinal.UniversalCost.cover_zero","KSFinal.UniversalCost.game_intrinsic","KSFinal.UniversalCost.pure_intrinsic","KSFinal.UniversalCost.form","KSFinal.UniversalCost.integer_games","KSFinal.UniversalCost.binary","KSFinal.UniversalCost.binary_total","KSFinal.UniversalCost.binary_zero","KSFinal.UniversalCost.pure_binary","KSFinal.UniversalCost.Universal","KSFinal.UniversalCost.quote_exact","KSFinal.UniversalCost.universal","KSFinal.UniversalCost.obstruction","KSFinal.UniversalCost.least_levels","KSFinal.UniversalCost.least_degree","KSFinal.UniversalCost.top","KSFinal.UniversalCost.top_entry","KSFinal.UniversalCost.root_read","KSFinal.UniversalCost.one_present","KSFinal.UniversalCost.full_conductor","KSFinal.UniversalCost.conjugate","KSFinal.UniversalCost.at_top","KSFinal.UniversalCost.injective","KSFinal.UniversalCost.realize","KSFinal.UniversalCost.ringTable","KSFinal.UniversalCost.ring_sum","KSFinal.UniversalCost.ring_zero","KSFinal.UniversalCost.ring_col","KSFinal.UniversalCost.evenMix","KSFinal.UniversalCost.even_loss","KSFinal.UniversalCost.average","KSFinal.UniversalCost.one_mix","KSFinal.UniversalCost.threshold","KSFinal.UniversalCost.single_intrinsic","KSFinal.UniversalCost.whole_grid"]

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
    assert len(set(wants)) == len(wants) == 107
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
    assert ls == set(UNIVERSALCOST), ls ^ set(UNIVERSALCOST)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_universalcost_') as tmp:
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
            if name in CHECKS or name == 'KSFinalUniversalCostCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==UNIVERSALCOSTAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalUniversalCostCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalUniversalCostCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
