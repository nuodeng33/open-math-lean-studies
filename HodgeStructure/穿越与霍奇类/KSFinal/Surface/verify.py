"""Assembly of dyadic Fermat tuples from arbitrary Hodge surfaces."""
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
SURFACE=["KSFinalSfParent","KSFinalSfGain","KSFinalSfClassify","KSFinalSfTest","KSFinalSfBuild","KSFinalSfTransfer","KSFinalSfFork","KSFinalSfFuse","KSFinalSfOrient","KSFinalSfPaint","KSFinalSfGreedy","KSFinalSfWitness","KSFinalSfDual","KSFinalSfExtremes","KSFinalSfIndependent","KSFinalSfBatch","KSFinalSfChain","KSFinalSfRepack","KSFinalSfSkip","KSFinalSfPrice","KSFinalSurfaceCheck"]
FOLDERS={"ChordOrder":"Chord","ChordDigit":"Chord","ChordCentre":"Chord","ChordShift":"Chord","ChordWord":"Chord","ChordErase":"Chord","ChordRead":"Chord","KSFinalDyTaylor":"Dyadic","KSFinalDyErase":"Dyadic","KSFinalDyTree":"Dyadic","KSFinalDyThree":"Dyadic","KSFinalDyUniversal":"Dyadic","KSFinalDyLevels":"Dyadic","KSFinalDyEndpoint":"Dyadic","KSFinalDyBranches":"Dyadic","KSFinalDyEight":"Dyadic","KSFinalDyFirst":"Dyadic","KSFinalDyFour":"Dyadic","KSFinalDyAlphabet":"Dyadic","KSFinalDyAssembly":"Dyadic","KSFinalDyNormal":"Dyadic","KSFinalDyFlat":"Dyadic","KSFinalDySelf":"Dyadic","KSFinalDyShift":"Dyadic","KSFinalDyQuartet":"Dyadic","KSFinalDyRadix":"Dyadic","KSFinalDyAnti":"Dyadic","KSFinalDyFold":"Dyadic","KSFinalDyInject":"Dyadic","KSFinalDyCyclic":"Dyadic","KSFinalDyScan":"Dyadic","KSFinalDySpectrum":"Dyadic","KSFinalDyEnumeration":"Dyadic","KSFinalDyAngle":"Dyadic","KSFinalDyBound":"Dyadic","KSFinalDyHodge":"Dyadic","KSFinalCcCut":"CellCost","KSFinalCcFlux":"CellCost","KSFinalCcPad":"CellCost","KSFinalCcPacket":"CellCost","KSFinalCcTrim":"CellCost","KSFinalCcPlan":"CellCost","KSFinalCcRun":"CellCost","KSFinalCcRealize":"CellCost","KSFinalCcCanonical":"CellCost","KSFinalCcProfile":"CellCost","KSFinalCcMonotone":"CellCost","KSFinalCcSlice":"CellCost","KSFinalCcStep":"CellCost","KSFinalCcLayer":"CellCost","KSFinalCcBoundary":"CellCost","KSFinalCcPeak":"CellCost","KSFinalCcLeaves":"CellCost","KSFinalCcCrown":"CellCost","KSFinalCcCeiling":"CellCost","KSFinalSfParent":"Surface","KSFinalSfGain":"Surface","KSFinalSfClassify":"Surface","KSFinalSfTest":"Surface","KSFinalSfBuild":"Surface","KSFinalSfTransfer":"Surface","KSFinalSfFork":"Surface","KSFinalSfFuse":"Surface","KSFinalSfOrient":"Surface","KSFinalSfPaint":"Surface","KSFinalSfGreedy":"Surface","KSFinalSfWitness":"Surface","KSFinalSfDual":"Surface","KSFinalSfExtremes":"Surface","KSFinalSfIndependent":"Surface","KSFinalSfBatch":"Surface","KSFinalSfChain":"Surface","KSFinalSfRepack":"Surface","KSFinalSfSkip":"Surface","KSFinalSfPrice":"Surface","KSFinalSurfaceCheck":"Surface"}
MODULES=list(FOLDERS)
CHECKS={}
SURFACEAUDIT=["KSFinal.Surface.Value","KSFinal.Surface.signal","KSFinal.Surface.Up","KSFinal.Surface.Up.ne","KSFinal.Surface.Up.strict","KSFinal.Surface.Up.asym","KSFinal.Surface.same_key","KSFinal.Surface.Up.unique","KSFinal.Surface.incoming","KSFinal.Surface.gain","KSFinal.Surface.Up.input","KSFinal.Surface.parent","KSFinal.Surface.gain_eq","KSFinal.Surface.gain_nonneg","KSFinal.Surface.sum_gain","KSFinal.Surface.pair_le","KSFinal.Surface.paired","KSFinal.Surface.absent","KSFinal.Surface.quartet_support","KSFinal.Surface.Test","KSFinal.Surface.score","KSFinal.Surface.score_signal","KSFinal.Surface.score_zero","KSFinal.Surface.score_add","KSFinal.Surface.signal_add","KSFinal.Surface.signal_zero","KSFinal.Surface.signal_pair","KSFinal.Surface.Test.two","KSFinal.Surface.Test.quartet","KSFinal.Surface.residue_total","KSFinal.Surface.four_makes","KSFinal.Surface.Build","KSFinal.Surface.Build.makes","KSFinal.Surface.Build.lower","KSFinal.Surface.opp_live","KSFinal.Surface.Build.live_all","KSFinal.Surface.pad_build","KSFinal.Surface.pad_remove","KSFinal.Surface.transfer","KSFinal.Surface.same_signal","KSFinal.Surface.point","KSFinal.Surface.fork","KSFinal.Surface.point_live","KSFinal.Surface.fork_size","KSFinal.Surface.fork_live","KSFinal.Surface.join_live","KSFinal.Surface.atom_live","KSFinal.Surface.gate_eq","KSFinal.Surface.simple","KSFinal.Surface.Up.sibling","KSFinal.Surface.unit","KSFinal.Surface.unit_self","KSFinal.Surface.unit_other","KSFinal.Surface.unit_read","KSFinal.Surface.unit_score","KSFinal.Surface.fuse","KSFinal.Surface.favors","KSFinal.Surface.Aligned","KSFinal.Surface.mass","KSFinal.Surface.reduce","KSFinal.Surface.reduce_apply","KSFinal.Surface.reduce_other","KSFinal.Surface.reduce_restore","KSFinal.Surface.reduce_mass","KSFinal.Surface.reduce_sign","KSFinal.Surface.reduce_align","KSFinal.Surface.sign_zero","KSFinal.Surface.aligned_nonneg","KSFinal.Surface.tip","KSFinal.Surface.paint","KSFinal.Surface.color_square","KSFinal.Surface.color_abs","KSFinal.Surface.color_fit","KSFinal.Surface.color_inj","KSFinal.Surface.paint_self","KSFinal.Surface.paint_other","KSFinal.Surface.clear","KSFinal.Surface.paint_test","KSFinal.Surface.paint_aligned","KSFinal.Surface.score_reduce","KSFinal.Surface.paint_improves","KSFinal.Surface.can_extend","KSFinal.Surface.can_pair","KSFinal.Surface.Witness","KSFinal.Surface.origin","KSFinal.Surface.split_one","KSFinal.Surface.split_two","KSFinal.Surface.deepest","KSFinal.Surface.solve","KSFinal.Surface.simultaneous","KSFinal.Surface.minmax","KSFinal.Surface.decision","KSFinal.Surface.amplitude","KSFinal.Surface.range_amplitude","KSFinal.Surface.amplitude_abs","KSFinal.Surface.halfTest","KSFinal.Surface.half_test","KSFinal.Surface.score_halves","KSFinal.Surface.test_ceiling","KSFinal.Surface.half_bound","KSFinal.Surface.between","KSFinal.Surface.Independent","KSFinal.Surface.weight","KSFinal.Surface.active","KSFinal.Surface.mask","KSFinal.Surface.mask_weight","KSFinal.Surface.independent_test","KSFinal.Surface.mask_active","KSFinal.Surface.active_independent","KSFinal.Surface.independent_formula","KSFinal.Surface.mapSignal","KSFinal.Surface.payoff","KSFinal.Surface.payoff_eq","KSFinal.Surface.Build.nsmul","KSFinal.Surface.Build.batch","KSFinal.Surface.Build.batch_one","KSFinal.Surface.Build.repeat_one","KSFinal.Surface.depth","KSFinal.Surface.axis","KSFinal.Surface.axis_level","KSFinal.Surface.next_axis","KSFinal.Surface.Tag","KSFinal.Surface.rod","KSFinal.Surface.tile","KSFinal.Surface.twin","KSFinal.Surface.bar","KSFinal.Surface.tile_exists","KSFinal.Surface.twin_exists","KSFinal.Surface.Family","KSFinal.Surface.family_exists","KSFinal.Surface.tile_sum","KSFinal.Surface.Family.one","KSFinal.Surface.Family.compact","KSFinal.Surface.packet","KSFinal.Surface.Family.direct","KSFinal.Surface.Family.upper","KSFinal.Surface.stepMask","KSFinal.Surface.skip","KSFinal.Surface.skip_test","KSFinal.Surface.skip_rod","KSFinal.Surface.skip_hit","KSFinal.Surface.Family.read","KSFinal.Surface.Family.dropout","KSFinal.Surface.Family.lower","KSFinal.Surface.Family.price","KSFinal.Surface.Family.proper","KSFinal.Surface.Family.full","KSFinal.Surface.Family.same_multiplicity","KSFinal.Surface.all_orders"]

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
    assert len(set(wants)) == len(wants) == 125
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
    assert ls == set(SURFACE), ls ^ set(SURFACE)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_surface_') as tmp:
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
            if name in CHECKS or name == 'KSFinalSurfaceCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==SURFACEAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalSurfaceCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalSurfaceCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
