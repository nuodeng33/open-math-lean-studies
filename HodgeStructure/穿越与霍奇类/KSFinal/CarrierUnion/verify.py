"""Simultaneous exact upward sets by signed integral sums."""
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
CARRIERUNION=["KSFinalCuPrimes","KSFinalCuRows","KSFinalCuCost","KSFinalCuVectors","KSFinalCuUpward","KSFinalCuUse","KSFinalCuNet","KSFinalCuAll","KSFinalCuFrontier","KSFinalCuShave","KSFinalCuBound","KSFinalCarrierUnionCheck"]
FOLDERS={"KSFinalCuPrimes":"CarrierUnion","KSFinalCuRows":"CarrierUnion","KSFinalCuCost":"CarrierUnion","KSFinalCuVectors":"CarrierUnion","KSFinalCuUpward":"CarrierUnion","KSFinalCuUse":"CarrierUnion","KSFinalCuNet":"CarrierUnion","KSFinalCuAll":"CarrierUnion","KSFinalCuFrontier":"CarrierUnion","KSFinalCuShave":"CarrierUnion","KSFinalCuBound":"CarrierUnion","KSFinalCarrierUnionCheck":"CarrierUnion"}
MODULES=list(FOLDERS)
CHECKS={}
CARRIERUNIONAUDIT=["KSFinal.CarrierUnion.Tags","KSFinal.CarrierUnion.canonical","KSFinal.CarrierUnion.Tags.token","KSFinal.CarrierUnion.Tags.positive","KSFinal.CarrierUnion.Tags.off","KSFinal.CarrierUnion.Tags.own","KSFinal.CarrierUnion.Tags.bucket","KSFinal.CarrierUnion.Tags.vanishes","KSFinal.CarrierUnion.Tags.detects","KSFinal.CarrierUnion.Tags.bucket_pos","KSFinal.CarrierUnion.Grid","KSFinal.CarrierUnion.Tags.target","KSFinal.CarrierUnion.Tags.key","KSFinal.CarrierUnion.Tags.target_pos","KSFinal.CarrierUnion.Tags.key_pos","KSFinal.CarrierUnion.Tags.distinct","KSFinal.CarrierUnion.Tags.total","KSFinal.CarrierUnion.Tags.full_row","KSFinal.CarrierUnion.cost","KSFinal.CarrierUnion.value","KSFinal.CarrierUnion.demand","KSFinal.CarrierUnion.Feasible","KSFinal.CarrierUnion.cost_le","KSFinal.CarrierUnion.buy","KSFinal.CarrierUnion.cost_buy","KSFinal.CarrierUnion.value_buy","KSFinal.CarrierUnion.menu","KSFinal.CarrierUnion.Slots","KSFinal.CarrierUnion.paint","KSFinal.CarrierUnion.nonempty_slots","KSFinal.CarrierUnion.count_slots","KSFinal.CarrierUnion.scale","KSFinal.CarrierUnion.encode","KSFinal.CarrierUnion.front","KSFinal.CarrierUnion.finite","KSFinal.CarrierUnion.Labels","KSFinal.CarrierUnion.need","KSFinal.CarrierUnion.fronts","KSFinal.CarrierUnion.cover","KSFinal.CarrierUnion.simultaneous","KSFinal.CarrierUnion.one","KSFinal.CarrierUnion.Use","KSFinal.CarrierUnion.Use.times","KSFinal.CarrierUnion.Use.signed","KSFinal.CarrierUnion.Use.sum","KSFinal.CarrierUnion.offers","KSFinal.CarrierUnion.unroll","KSFinal.CarrierUnion.subadd","KSFinal.CarrierUnion.cost_neg","KSFinal.CarrierUnion.value_add","KSFinal.CarrierUnion.value_neg","KSFinal.CarrierUnion.take_one","KSFinal.CarrierUnion.net","KSFinal.CarrierUnion.use_iff","KSFinal.CarrierUnion.Allow","KSFinal.CarrierUnion.all","KSFinal.CarrierUnion.Width.feasible","KSFinal.CarrierUnion.Width.frontier","KSFinal.CarrierUnion.Width.floor","KSFinal.CarrierUnion.Width.exact_frontier","KSFinal.CarrierUnion.Width.invisible","KSFinal.CarrierUnion.opposite","KSFinal.CarrierUnion.toward","KSFinal.CarrierUnion.size","KSFinal.CarrierUnion.tick","KSFinal.CarrierUnion.size_le","KSFinal.CarrierUnion.descend","KSFinal.CarrierUnion.Cheap","KSFinal.CarrierUnion.shorten","KSFinal.CarrierUnion.bounded"]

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
    assert len(set(wants)) == len(wants) == 57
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
    assert ls == set(CARRIERUNION), ls ^ set(CARRIERUNION)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_carrierunion_') as tmp:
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
            if name in CHECKS or name == 'KSFinalCarrierUnionCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==CARRIERUNIONAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalCarrierUnionCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalCarrierUnionCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
