"""A Helly bound for exact sharing on dyadic Hodge surface words."""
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
HELLY=["KSFinalHlRequest","KSFinalHlLimit","KSFinalHlPropagate","KSFinalHlChildren","KSFinalHlChoose","KSFinalHlGlue","KSFinalHlShape","KSFinalHlFaces","KSFinalHlOptimal","KSFinalHlRestriction","KSFinalHlRoad","KSFinalHlColor","KSFinalHlQuad","KSFinalHlRegroup","KSFinalHlExact","KSFinalHlEnds","KSFinalHellyCheck"]
FOLDERS={"ChordOrder":"Chord","ChordDigit":"Chord","ChordCentre":"Chord","ChordShift":"Chord","ChordWord":"Chord","ChordErase":"Chord","ChordRead":"Chord","KSFinalDyTaylor":"Dyadic","KSFinalDyErase":"Dyadic","KSFinalDyTree":"Dyadic","KSFinalDyThree":"Dyadic","KSFinalDyUniversal":"Dyadic","KSFinalDyLevels":"Dyadic","KSFinalDyEndpoint":"Dyadic","KSFinalDyBranches":"Dyadic","KSFinalDyEight":"Dyadic","KSFinalDyFirst":"Dyadic","KSFinalDyFour":"Dyadic","KSFinalDyAlphabet":"Dyadic","KSFinalDyAssembly":"Dyadic","KSFinalDyNormal":"Dyadic","KSFinalDyFlat":"Dyadic","KSFinalDySelf":"Dyadic","KSFinalDyShift":"Dyadic","KSFinalDyQuartet":"Dyadic","KSFinalDyRadix":"Dyadic","KSFinalDyAnti":"Dyadic","KSFinalDyFold":"Dyadic","KSFinalDyInject":"Dyadic","KSFinalDyCyclic":"Dyadic","KSFinalDyScan":"Dyadic","KSFinalDySpectrum":"Dyadic","KSFinalDyEnumeration":"Dyadic","KSFinalDyAngle":"Dyadic","KSFinalDyBound":"Dyadic","KSFinalDyHodge":"Dyadic","KSFinalCcCut":"CellCost","KSFinalCcFlux":"CellCost","KSFinalCcPad":"CellCost","KSFinalCcPacket":"CellCost","KSFinalCcTrim":"CellCost","KSFinalCcPlan":"CellCost","KSFinalCcRun":"CellCost","KSFinalCcRealize":"CellCost","KSFinalCcCanonical":"CellCost","KSFinalCcProfile":"CellCost","KSFinalCcMonotone":"CellCost","KSFinalCcSlice":"CellCost","KSFinalCcStep":"CellCost","KSFinalCcLayer":"CellCost","KSFinalCcBoundary":"CellCost","KSFinalCcPeak":"CellCost","KSFinalCcLeaves":"CellCost","KSFinalCcCrown":"CellCost","KSFinalCcCeiling":"CellCost","KSFinalSfParent":"Surface","KSFinalSfGain":"Surface","KSFinalSfClassify":"Surface","KSFinalSfTest":"Surface","KSFinalSfBuild":"Surface","KSFinalSfTransfer":"Surface","KSFinalSfFork":"Surface","KSFinalSfFuse":"Surface","KSFinalSfOrient":"Surface","KSFinalSfPaint":"Surface","KSFinalSfGreedy":"Surface","KSFinalSfWitness":"Surface","KSFinalSfDual":"Surface","KSFinalSfExtremes":"Surface","KSFinalSfIndependent":"Surface","KSFinalSfBatch":"Surface","KSFinalSfChain":"Surface","KSFinalSfRepack":"Surface","KSFinalSfSkip":"Surface","KSFinalSfPrice":"Surface","KSFinalHlRequest":"Helly","KSFinalHlLimit":"Helly","KSFinalHlPropagate":"Helly","KSFinalHlChildren":"Helly","KSFinalHlChoose":"Helly","KSFinalHlGlue":"Helly","KSFinalHlShape":"Helly","KSFinalHlFaces":"Helly","KSFinalHlOptimal":"Helly","KSFinalHlRestriction":"Helly","KSFinalHlRoad":"Helly","KSFinalHlColor":"Helly","KSFinalHlQuad":"Helly","KSFinalHlRegroup":"Helly","KSFinalHlExact":"Helly","KSFinalHlEnds":"Helly","KSFinalHellyCheck":"Helly"}
MODULES=list(FOLDERS)
CHECKS={}
HELLYAUDIT=["KSFinal.Helly.Ask","KSFinal.Helly.Fits","KSFinal.Helly.Shared","KSFinal.Helly.Local","KSFinal.Helly.insists","KSFinal.Helly.Single","KSFinal.Helly.Link","KSFinal.Helly.Locked","KSFinal.Helly.Fits.restrict","KSFinal.Helly.Forces","KSFinal.Helly.Forces.weaken","KSFinal.Helly.Forces.pair","KSFinal.Helly.Forces.satisfy","KSFinal.Helly.force_one","KSFinal.Helly.height","KSFinal.Helly.cap","KSFinal.Helly.room","KSFinal.Helly.away","KSFinal.Helly.Pin","KSFinal.Helly.Safe","KSFinal.Helly.Marked","KSFinal.Helly.Allow","KSFinal.Helly.cap_one","KSFinal.Helly.cap_join","KSFinal.Helly.linked","KSFinal.Helly.flipped","KSFinal.Helly.different","KSFinal.Helly.marked_sign","KSFinal.Helly.edge_sign","KSFinal.Helly.guarded","KSFinal.Helly.pin_one","KSFinal.Helly.Pin.parent","KSFinal.Helly.Marked.left","KSFinal.Helly.Marked.safe","KSFinal.Helly.Marked.upgrade","KSFinal.Helly.Marked.agree","KSFinal.Helly.Marked.no_reverse","KSFinal.Helly.Pin.choose","KSFinal.Helly.Match","KSFinal.Helly.blank","KSFinal.Helly.default_value","KSFinal.Helly.give_child","KSFinal.Helly.give_parent","KSFinal.Helly.lift_marked","KSFinal.Helly.lift_test","KSFinal.Helly.Prefix","KSFinal.Helly.can_pick","KSFinal.Helly.partial_solution","KSFinal.Helly.glue","KSFinal.Helly.shared_iff","KSFinal.Helly.color_of_one","KSFinal.Helly.shape","KSFinal.Helly.goal","KSFinal.Helly.Locked.change","KSFinal.Helly.Locked.both","KSFinal.Helly.one_lock","KSFinal.Helly.link_lock","KSFinal.Helly.mul_sign","KSFinal.Helly.face_lock","KSFinal.Helly.add_goal","KSFinal.Helly.Best","KSFinal.Helly.locked","KSFinal.Helly.optimal","KSFinal.Helly.optimal_locked","KSFinal.Helly.pair_optimum","KSFinal.Helly.build_all","KSFinal.Helly.tight_all","KSFinal.Helly.batch_iff","KSFinal.Helly.additivity","KSFinal.Helly.small_failure","KSFinal.Helly.leftEnd","KSFinal.Helly.rightEnd","KSFinal.Helly.road","KSFinal.Helly.pathIndex","KSFinal.Helly.path_index","KSFinal.Helly.road_up","KSFinal.Helly.road_down","KSFinal.Helly.road_link","KSFinal.Helly.index_step","KSFinal.Helly.shade","KSFinal.Helly.shade_valid","KSFinal.Helly.spot","KSFinal.Helly.piece","KSFinal.Helly.domino","KSFinal.Helly.shade_spot","KSFinal.Helly.shade_piece","KSFinal.Helly.adjacent_quad","KSFinal.Helly.single_quad","KSFinal.Helly.piece_exists","KSFinal.Helly.domino_exists","KSFinal.Helly.Team","KSFinal.Helly.team_exists","KSFinal.Helly.piece_sum","KSFinal.Helly.Team.one","KSFinal.Helly.Team.compact","KSFinal.Helly.Team.price_one","KSFinal.Helly.Team.price","KSFinal.Helly.Team.price_full","KSFinal.Helly.Team.short","KSFinal.Helly.Team.individual","KSFinal.Helly.sharp","KSFinal.Helly.Sufficient","KSFinal.Helly.upper","KSFinal.Helly.exact_helly","KSFinal.Helly.no_paid","KSFinal.Helly.empty_level","KSFinal.Helly.post","KSFinal.Helly.small_unit","KSFinal.Helly.single_level"]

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
    assert len(set(wants)) == len(wants) == 113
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
    ap.add_argument('--chord',type=Path,default=ROOT.parent.parent/'Chord')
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
    assert ls == set(HELLY), ls ^ set(HELLY)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_helly_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=(args.chord if FOLDERS[name]=='Chord' else ROOT.parent/FOLDERS[name])
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalHellyCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==HELLYAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalHellyCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalHellyCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
