"""Weights, dominant paths and equality of rational polytopes."""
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
HODGEWIDTH=["KSFinalHwWords","KSFinalHwFace","KSFinalHwPeel","KSFinalHwClear","KSFinalHwCriterion","KSFinalHwChamber","KSFinalHwPaths","KSFinalHwCount","KSFinalHwRay","KSFinalHwGap","KSFinalHwWeyl","KSFinalHwPeriod","KSFinalHwCube","KSFinalHodgeWidthCheck"]
FOLDERS={"KSFinalHwWords":"HodgeWidth","KSFinalHwFace":"HodgeWidth","KSFinalHwPeel":"HodgeWidth","KSFinalHwClear":"HodgeWidth","KSFinalHwCriterion":"HodgeWidth","KSFinalHwChamber":"HodgeWidth","KSFinalHwPaths":"HodgeWidth","KSFinalHwCount":"HodgeWidth","KSFinalHwRay":"HodgeWidth","KSFinalHwGap":"HodgeWidth","KSFinalHwWeyl":"HodgeWidth","KSFinalHwPeriod":"HodgeWidth","KSFinalHwCube":"HodgeWidth","KSFinalHodgeWidthCheck":"HodgeWidth"}
MODULES=list(FOLDERS)
CHECKS={}
HODGEWIDTHAUDIT=["KSFinal.HodgeWidth.Vec","KSFinal.HodgeWidth.RatVec","KSFinal.HodgeWidth.Signs","KSFinal.HodgeWidth.Paired","KSFinal.HodgeWidth.Word","KSFinal.HodgeWidth.Reach","KSFinal.HodgeWidth.Fits","KSFinal.HodgeWidth.Exact","KSFinal.HodgeWidth.single","KSFinal.HodgeWidth.Word.plus","KSFinal.HodgeWidth.Word.opposite","KSFinal.HodgeWidth.Word.repeat","KSFinal.HodgeWidth.Reach.plus","KSFinal.HodgeWidth.Reach.times","KSFinal.HodgeWidth.Reach.neg","KSFinal.HodgeWidth.Reach.intTimes","KSFinal.HodgeWidth.Word.fits","KSFinal.HodgeWidth.lift","KSFinal.HodgeWidth.Box","KSFinal.HodgeWidth.Known","KSFinal.HodgeWidth.P","KSFinal.HodgeWidth.Q","KSFinal.HodgeWidth.OnFace","KSFinal.HodgeWidth.Good","KSFinal.HodgeWidth.known_letter","KSFinal.HodgeWidth.signs_good","KSFinal.HodgeWidth.good_convex","KSFinal.HodgeWidth.face_witness","KSFinal.HodgeWidth.inside","KSFinal.HodgeWidth.average","KSFinal.HodgeWidth.Word.known","KSFinal.HodgeWidth.in_Q","KSFinal.HodgeWidth.peel_fit","KSFinal.HodgeWidth.peel","KSFinal.HodgeWidth.of_equality","KSFinal.HodgeWidth.Denom","KSFinal.HodgeWidth.Denom.add","KSFinal.HodgeWidth.Denom.scale","KSFinal.HodgeWidth.clear_span","KSFinal.HodgeWidth.fit_from_box","KSFinal.HodgeWidth.clear_point","KSFinal.HodgeWidth.average_step","KSFinal.HodgeWidth.Word.in_P","KSFinal.HodgeWidth.of_exact","KSFinal.HodgeWidth.criterion","KSFinal.HodgeWidth.average_scale","KSFinal.HodgeWidth.Fits.scale","KSFinal.HodgeWidth.persistent_gap","KSFinal.HodgeWidth.Chamber","KSFinal.HodgeWidth.Chamber.dominant","KSFinal.HodgeWidth.Chamber.reflect","KSFinal.HodgeWidth.Chamber.zero","KSFinal.HodgeWidth.Chamber.reflect_add","KSFinal.HodgeWidth.Chamber.reflected","KSFinal.HodgeWidth.Chamber.shift_bound","KSFinal.HodgeWidth.Chamber.Path","KSFinal.HodgeWidth.Chamber.end_step","KSFinal.HodgeWidth.Chamber.word_iff","KSFinal.HodgeWidth.Chamber.path_exists","KSFinal.HodgeWidth.count","KSFinal.HodgeWidth.resultant","KSFinal.HodgeWidth.count_plus","KSFinal.HodgeWidth.resultant_plus","KSFinal.HodgeWidth.Word.counts","KSFinal.HodgeWidth.words_from_counts","KSFinal.HodgeWidth.subtract_counts","KSFinal.HodgeWidth.feasible","KSFinal.HodgeWidth.atoms","KSFinal.HodgeWidth.finite_atoms","KSFinal.HodgeWidth.peel_atom","KSFinal.HodgeWidth.slope_on_words","KSFinal.HodgeWidth.ray_minimum","KSFinal.HodgeWidth.pad","KSFinal.HodgeWidth.exact_at_minimum","KSFinal.HodgeWidth.gap_grows","KSFinal.HodgeWidth.finite_endpoints","KSFinal.HodgeWidth.Chamber.Compatible","KSFinal.HodgeWidth.Chamber.Same","KSFinal.HodgeWidth.Chamber.conjugate","KSFinal.HodgeWidth.Chamber.criterion_path","KSFinal.HodgeWidth.period_stabilizes","KSFinal.HodgeWidth.minimum_costs","KSFinal.HodgeWidth.eventual_linear","KSFinal.HodgeWidth.cube","KSFinal.HodgeWidth.cube_signs","KSFinal.HodgeWidth.cube_pair","KSFinal.HodgeWidth.cube_all","KSFinal.HodgeWidth.cube_equal","KSFinal.HodgeWidth.cube_finite","KSFinal.HodgeWidth.cube_path"]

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
    assert len(set(wants)) == len(wants) == 53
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
    assert ls == set(HODGEWIDTH), ls ^ set(HODGEWIDTH)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_hodgewidth_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=ROOT.parent/FOLDERS[name]
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalHodgeWidthCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==HODGEWIDTHAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalHodgeWidthCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalHodgeWidthCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
