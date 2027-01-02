"""Bounded codimension of products and thresholds for paired quadratic rows.
Rebuild from source with pinned packages. No geometric hypotheses as axioms.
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
MODULES=["RjWord","RjEscape","RjSplit","RjShell","RjPivot","RjPair","RjBlock","RjBound","RjTrace","RjLoss","RjThreshold","RjEdge","RjAudit"]
AUDITED=["RankJump.Word","RankJump.wt","RankJump.ray","RankJump.put","RankJump.ray_wt","RankJump.add_wt","RankJump.ray_add","RankJump.take_rest","RankJump.split_wt","RankJump.outskirts","RankJump.large_pair","RankJump.turn","RankJump.turn_wt","RankJump.turn_inj","RankJump.twin","RankJump.keep","RankJump.avoid","RankJump.good_split","RankJump.bound_wt","RankJump.sector","RankJump.mem_sector","RankJump.shell","RankJump.mem_shell","RankJump.stamp","RankJump.recover","RankJump.shell_bound","RankJump.prior","RankJump.prior_more","RankJump.pivots","RankJump.inside","RankJump.pair","RankJump.from_shell","RankJump.bound","RankJump.Motion","RankJump.zero_pair","RankJump.tangent_bound","RankJump.price","RankJump.budget","RankJump.Counts","RankJump.Counts.charge","RankJump.Counts.gap","RankJump.Counts.line","RankJump.high","RankJump.low","RankJump.first","RankJump.Counts.Before","RankJump.Counts.Plane","RankJump.Counts.Pencil","RankJump.Counts.Faces","RankJump.Counts.near","RankJump.Counts.grouped","RankJump.Counts.no_plane","RankJump.Counts.no_line","RankJump.Counts.sharp","RankJump.regular","RankJump.secant","RankJump.edge","RankJump.Motion.fixed","RankJump.Motion.vary","RankJump.Counts.N","RankJump.Counts.d","RankJump.Counts.m","RankJump.Counts.a","RankJump.Counts.s","RankJump.Counts.other","RankJump.Counts.dim","RankJump.Counts.z","RankJump.Counts.u","RankJump.Counts.v","RankJump.Counts.cap","RankJump.Counts.cells","RankJump.Counts.large","RankJump.Counts.enough","RankJump.Counts.high","RankJump.Counts.full","RankJump.Counts.known","RankJump.Counts.room","RankJump.Counts.width","RankJump.Counts.gain","RankJump.Counts.limit","RankJump.Counts.Faces.plane_rule","RankJump.Counts.Faces.line_rule"]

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
    assert len(set(wants)) == len(wants) == 29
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
    with tempfile.TemporaryDirectory(prefix='rankjump_') as tmp:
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
            if name=='RjAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (base and local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Additional module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh RjAudit',flush=True)
        print(run([checker,'--verbose','--fresh','RjAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
