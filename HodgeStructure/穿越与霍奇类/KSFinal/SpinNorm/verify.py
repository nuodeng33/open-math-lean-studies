"""Cube witnesses from CM sign types and an explicit quadratic carrier."""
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
SPINNORM=["KSFinalSnTrace","KSFinalSnCarrier","KSFinalSnWords","KSFinalSnRecipes","KSFinalSnPieces","KSFinalSnStack","KSFinalSnPeak","KSFinalSnExact","KSFinalSnEdge","KSFinalSnVisible","KSFinalSnProbe","KSFinalSnSparse","KSFinalSnShared","KSFinalSnTwo","KSFinalSnBlocks","KSFinalSnOrbit","KSFinalSpinNormCheck"]
FOLDERS={"KSFinalSnTrace":"SpinNorm","KSFinalSnCarrier":"SpinNorm","KSFinalSnWords":"SpinNorm","KSFinalSnRecipes":"SpinNorm","KSFinalSnPieces":"SpinNorm","KSFinalSnStack":"SpinNorm","KSFinalSnPeak":"SpinNorm","KSFinalSnExact":"SpinNorm","KSFinalSnEdge":"SpinNorm","KSFinalSnVisible":"SpinNorm","KSFinalSnProbe":"SpinNorm","KSFinalSnSparse":"SpinNorm","KSFinalSnShared":"SpinNorm","KSFinalSnTwo":"SpinNorm","KSFinalSnBlocks":"SpinNorm","KSFinalSnOrbit":"SpinNorm","KSFinalSpinNormCheck":"SpinNorm"}
MODULES=list(FOLDERS)
CHECKS={}
SPINNORMAUDIT=["KSFinal.SpinNorm.V","KSFinal.SpinNorm.F","KSFinal.SpinNorm.mulF","KSFinal.SpinNorm.lam","KSFinal.SpinNorm.rad","KSFinal.SpinNorm.traceForm","KSFinal.SpinNorm.diagForm","KSFinal.SpinNorm.left","KSFinal.SpinNorm.leftInv","KSFinal.SpinNorm.left_right","KSFinal.SpinNorm.left_left","KSFinal.SpinNorm.trace_diagonal","KSFinal.SpinNorm.target","KSFinal.SpinNorm.right","KSFinal.SpinNorm.rightInv","KSFinal.SpinNorm.right_right","KSFinal.SpinNorm.right_left","KSFinal.SpinNorm.target_diagonal","KSFinal.SpinNorm.carrier","KSFinal.SpinNorm.carrier_iso","KSFinal.SpinNorm.Slot","KSFinal.SpinNorm.Bag","KSFinal.SpinNorm.Mask","KSFinal.SpinNorm.total","KSFinal.SpinNorm.mass","KSFinal.SpinNorm.width","KSFinal.SpinNorm.Supported","KSFinal.SpinNorm.Rich","KSFinal.SpinNorm.Tied","KSFinal.SpinNorm.Tile","KSFinal.SpinNorm.Fits","KSFinal.SpinNorm.total_of_tied","KSFinal.SpinNorm.total_neg","KSFinal.SpinNorm.total_sub","KSFinal.SpinNorm.Tied.neg","KSFinal.SpinNorm.Tied.dual","KSFinal.SpinNorm.Tied.sub","KSFinal.SpinNorm.mass_neg","KSFinal.SpinNorm.mass_zero","KSFinal.SpinNorm.mass_nn","KSFinal.SpinNorm.mass_add_le","KSFinal.SpinNorm.Fits.mass_eq","KSFinal.SpinNorm.Fits.support","KSFinal.SpinNorm.supported_neg","KSFinal.SpinNorm.Paid","KSFinal.SpinNorm.Cup","KSFinal.SpinNorm.Paid.lower","KSFinal.SpinNorm.Tight","KSFinal.SpinNorm.Tight.neg","KSFinal.SpinNorm.Tight.dual","KSFinal.SpinNorm.Tight.extend","KSFinal.SpinNorm.unitAt","KSFinal.SpinNorm.diff","KSFinal.SpinNorm.duo","KSFinal.SpinNorm.comp","KSFinal.SpinNorm.unit_total","KSFinal.SpinNorm.duo_total","KSFinal.SpinNorm.diff_total","KSFinal.SpinNorm.duo_mass","KSFinal.SpinNorm.diff_mass","KSFinal.SpinNorm.comp_tied","KSFinal.SpinNorm.comp_mass","KSFinal.SpinNorm.comp_self","KSFinal.SpinNorm.tile_diff","KSFinal.SpinNorm.tile_duo","KSFinal.SpinNorm.fit_diff","KSFinal.SpinNorm.fit_duo","KSFinal.SpinNorm.tight_zero","KSFinal.SpinNorm.tight_six","KSFinal.SpinNorm.mass_times","KSFinal.SpinNorm.Tight.times","KSFinal.SpinNorm.peak","KSFinal.SpinNorm.tower","KSFinal.SpinNorm.positive","KSFinal.SpinNorm.nonneg","KSFinal.SpinNorm.balance_recipe","KSFinal.SpinNorm.minimum_and_degree","KSFinal.SpinNorm.total_le_mass","KSFinal.SpinNorm.mass_le_total_neg","KSFinal.SpinNorm.Cup.four","KSFinal.SpinNorm.allFour","KSFinal.SpinNorm.firstTwo","KSFinal.SpinNorm.sharp_on_three","KSFinal.SpinNorm.observed","KSFinal.SpinNorm.total_four","KSFinal.SpinNorm.observed_iff","KSFinal.SpinNorm.observed_recipe","KSFinal.SpinNorm.missing_source","KSFinal.SpinNorm.span_detects","KSFinal.SpinNorm.Pair","KSFinal.SpinNorm.Double","KSFinal.SpinNorm.pairDot","KSFinal.SpinNorm.measure","KSFinal.SpinNorm.mixed","KSFinal.SpinNorm.mixed_add","KSFinal.SpinNorm.mixed_scale","KSFinal.SpinNorm.mixed_symm","KSFinal.SpinNorm.mixed_self","KSFinal.SpinNorm.probe_two","KSFinal.SpinNorm.sparse_witness","KSFinal.SpinNorm.trial_count","KSFinal.SpinNorm.shared","KSFinal.SpinNorm.perp","KSFinal.SpinNorm.wedge","KSFinal.SpinNorm.wedge_reverse","KSFinal.SpinNorm.pair_injective","KSFinal.SpinNorm.orbit_separates","KSFinal.SpinNorm.readRow","KSFinal.SpinNorm.read_value","KSFinal.SpinNorm.read_nonzero","KSFinal.SpinNorm.two_probes","KSFinal.SpinNorm.dot_range","KSFinal.SpinNorm.dot_kernel","KSFinal.SpinNorm.joint_outputs","KSFinal.SpinNorm.aSign","KSFinal.SpinNorm.bSign","KSFinal.SpinNorm.rAct","KSFinal.SpinNorm.jAct","KSFinal.SpinNorm.d4_action","KSFinal.SpinNorm.a_orbits","KSFinal.SpinNorm.b_orbits","KSFinal.SpinNorm.pairs_cross","KSFinal.SpinNorm.overlap","KSFinal.SpinNorm.two_frames","KSFinal.SpinNorm.four_cross"]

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
    assert len(set(wants)) == len(wants) == 60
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
    assert ls == set(SPINNORM), ls ^ set(SPINNORM)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_spinnorm_') as tmp:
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
            if name in CHECKS or name == 'KSFinalSpinNormCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==SPINNORMAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalSpinNormCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalSpinNormCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
