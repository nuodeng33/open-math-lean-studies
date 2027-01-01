"""Proof replay for grouped homogeneous words and their determinant exponents.
Use only pinned libraries and the local proofs plus their audit module.
"""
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
MODULES=["VolumeWreathBase","VolumeWreathFloor","VolumeWreathInsert","VolumeWreathRead","VolumeWreathTower","VolumeWreathReal","VolumeWreathBound","VolumeWreathMain","VolumeWreathMotion","VolumeWreathParity","VolumeWreathPeel","VolumeWreathAudit"]
AUDITED=["VolumeWreath.Palette","VolumeWreath.Palette.low","VolumeWreath.Palette.r","VolumeWreath.Palette.Word","VolumeWreath.Palette.count","VolumeWreath.Palette.size","VolumeWreath.Palette.simple","VolumeWreath.Palette.ext_count","VolumeWreath.Palette.bounded","VolumeWreath.Palette.encode","VolumeWreath.Palette.wordFinite","VolumeWreath.Palette.weight","VolumeWreath.Palette.excess","VolumeWreath.Palette.split","VolumeWreath.Palette.cap","VolumeWreath.Palette.away","VolumeWreath.Palette.floor_cap","VolumeWreath.Palette.fill","VolumeWreath.Palette.next_min","VolumeWreath.Palette.volume","VolumeWreath.Palette.volume_weight","VolumeWreath.Palette.volume_only","VolumeWreath.Palette.step","VolumeWreath.Palette.atom","VolumeWreath.Palette.atom_total","VolumeWreath.Palette.self","VolumeWreath.Palette.other","VolumeWreath.Palette.lift","VolumeWreath.Palette.lift_count","VolumeWreath.Palette.lift_self","VolumeWreath.Palette.lift_weight","VolumeWreath.Palette.entry_cost","VolumeWreath.Palette.lift_only","VolumeWreath.Palette.atDegree","VolumeWreath.Palette.pay","VolumeWreath.Palette.expand","VolumeWreath.Palette.at_lift","VolumeWreath.Palette.above","VolumeWreath.Palette.at_term","VolumeWreath.Palette.no_early","VolumeWreath.Palette.transfer","VolumeWreath.Palette.on_floor","VolumeWreath.Palette.total","VolumeWreath.Palette.isolate","VolumeWreath.Palette.copies","VolumeWreath.Palette.strict","VolumeWreath.Palette.once","VolumeWreath.Palette.RealForm","VolumeWreath.Palette.RealForm.grade","VolumeWreath.Palette.RealForm.reflect","VolumeWreath.Palette.RealForm.reindex","VolumeWreath.Palette.RealForm.twice","VolumeWreath.Palette.RealForm.half","VolumeWreath.Palette.RealForm.split_weight","VolumeWreath.Palette.RealForm.step","VolumeWreath.Palette.RealForm.floor_fixed","VolumeWreath.Palette.RealForm.even","VolumeWreath.Palette.RealForm.parity","VolumeWreath.Palette.top","VolumeWreath.Palette.width","VolumeWreath.Palette.scale","VolumeWreath.Palette.slots","VolumeWreath.Palette.degree","VolumeWreath.Palette.room","VolumeWreath.Palette.top_parity","VolumeWreath.Palette.total_even","VolumeWreath.Palette.read","VolumeWreath.Palette.read_total","VolumeWreath.Palette.graded","VolumeWreath.Palette.only_bottom","VolumeWreath.Palette.main","VolumeWreath.Palette.Motion","VolumeWreath.Palette.Motion.inv","VolumeWreath.Palette.Motion.move","VolumeWreath.Palette.Motion.moved","VolumeWreath.Palette.Motion.reverse","VolumeWreath.Palette.Motion.reverseInv","VolumeWreath.Palette.Motion.pay_move","VolumeWreath.Palette.Motion.move_weight","VolumeWreath.Palette.Motion.step","VolumeWreath.Palette.Motion.equivariant","VolumeWreath.Palette.Motion.stable","VolumeWreath.Palette.constant_on_grade","VolumeWreath.Palette.copiesAt","VolumeWreath.Palette.untouched","VolumeWreath.Palette.descend","VolumeWreath.Palette.pair_lower","VolumeWreath.variance_term","VolumeWreath.peel_moment","VolumeWreath.peel"]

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
    assert len(set(wants)) == len(wants) == 42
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
    ap.add_argument('--fresh',action='store_true',help='documentary flag, fresh replay always runs')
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
    with tempfile.TemporaryDirectory(prefix='volwr_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='VolumeWreathAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh VolumeWreathAudit',flush=True)
        print(run([checker,'--verbose','--fresh','VolumeWreathAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
