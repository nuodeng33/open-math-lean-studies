"""Simultaneously generic limit weights and incidence dimensions for supports."""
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
SUPPORTLIMIT=["KSFinalSlBase","KSFinalSlRadius","KSFinalSlInitial","KSFinalSlUniform","KSFinalSlCubic","KSFinalSlFibers","KSFinalSlDimension","KSFinalSlEndpoint","KSFinalSlFace","KSFinalSlJoint","KSFinalSlDiagonal","KSFinalSlSym","KSFinalSlProjection","KSFinalSupportLimitCheck"]
FOLDERS={"KSFinalSlBase":"SupportLimit","KSFinalSlRadius":"SupportLimit","KSFinalSlInitial":"SupportLimit","KSFinalSlUniform":"SupportLimit","KSFinalSlCubic":"SupportLimit","KSFinalSlFibers":"SupportLimit","KSFinalSlDimension":"SupportLimit","KSFinalSlEndpoint":"SupportLimit","KSFinalSlFace":"SupportLimit","KSFinalSlJoint":"SupportLimit","KSFinalSlDiagonal":"SupportLimit","KSFinalSlSym":"SupportLimit","KSFinalSlProjection":"SupportLimit","KSFinalSupportLimitCheck":"SupportLimit"}
MODULES=list(FOLDERS)
CHECKS={}
SUPPORTLIMITAUDIT=["KSFinal.SupportLimit.digits","KSFinal.SupportLimit.head","KSFinal.SupportLimit.bounded","KSFinal.SupportLimit.injective","KSFinal.SupportLimit.Exponent","KSFinal.SupportLimit.weight","KSFinal.SupportLimit.different","KSFinal.SupportLimit.radii","KSFinal.SupportLimit.minimum","KSFinal.SupportLimit.simultaneous","KSFinal.SupportLimit.vanish_power","KSFinal.SupportLimit.initial","KSFinal.SupportLimit.leading","KSFinal.SupportLimit.recover","KSFinal.SupportLimit.substitution","KSFinal.SupportLimit.torus","KSFinal.SupportLimit.Comparison","KSFinal.SupportLimit.Comparison.all","KSFinal.SupportLimit.Comparison.rank","KSFinal.SupportLimit.Comparison.saturated","KSFinal.SupportLimit.dimension","KSFinal.SupportLimit.chart","KSFinal.SupportLimit.Effective","KSFinal.SupportLimit.Effective.covered","KSFinal.SupportLimit.Effective.in_segment","KSFinal.SupportLimit.Effective.face","KSFinal.SupportLimit.Effective.positive","KSFinal.SupportLimit.Effective.sum_mem","KSFinal.SupportLimit.Effective.supports","KSFinal.SupportLimit.Effective.joint","KSFinal.SupportLimit.Preserves","KSFinal.SupportLimit.zero_others","KSFinal.SupportLimit.axis","KSFinal.SupportLimit.Stable","KSFinal.SupportLimit.Contains","KSFinal.SupportLimit.Stable.shift","KSFinal.SupportLimit.Stable.through","KSFinal.SupportLimit.Stable.insert","KSFinal.SupportLimit.Stable.all","KSFinal.SupportLimit.projection"]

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
    assert len(set(wants)) == len(wants) == 44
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
    assert ls == set(SUPPORTLIMIT), ls ^ set(SUPPORTLIMIT)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_supportlimit_') as tmp:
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
            if name in CHECKS or name == 'KSFinalSupportLimitCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==SUPPORTLIMITAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalSupportLimitCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalSupportLimitCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
