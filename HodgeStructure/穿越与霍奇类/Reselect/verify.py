"""Reoptimizing pole tables under a common late-attainment hypothesis.
Recompile the ten imported Slope modules along with this package.
Build all local Lean files and replay the complete environment.
Run on Python 3.10+ with assertions enabled.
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
PARENTS=["SlopeData","SlopeShift","SlopeAdvance","SlopeExact","SlopeTop","SlopeLine","SlopeOrder","SlopeWeight","SlopeFace","SlopeRegular"]
MODULES=PARENTS+["ReselectTail","ReselectGrid","ReselectGap","ReselectFamily","ReselectMin","ReselectTube","ReselectLimit","ReselectTruncated","ReselectInput","ReselectSharp","ReselectFinal","ReselectForced","ReselectOutcome","ReselectAudit"]
AUDITED=["Reselection.Tail.cut","Reselection.Tail.prepare","Reselection.Tail.step","Reselection.Tail.rational","Reselection.Tail.below_line","Reselection.Tail.noninc","Reselection.Tail.exact","Reselection.rate_le","Reselection.le_rate","Reselection.rate_nn","Reselection.bill_le","Reselection.Family.paid","Reselection.Family.winner","Reselection.cheap_le","Reselection.best_le","Reselection.cut_rate","Reselection.Family.mono","Reselection.Family.bounded","Reselection.Family.never","Reselection.Family.nonneg","Reselection.Family.tail","Reselection.Family.upper","Reselection.Family.lower","Reselection.Family.increasing","Reselection.Tail.scaled_limit","Reselection.Family.converges","PoleSequence.OrderFn.short","PoleSequence.OrderFn.earlier","Reselection.Certified.paid_rate","Reselection.Certified.jump","Reselection.Certified.into","Reselection.Tail.sharp","Reselection.Family.tube","Reselection.Ready.no_integer","Reselection.Family.forced","Reselection.Certified.outcome","PoleSequence.OrderFn.power_face","PoleSequence.OrderFn.price_bound","PoleSequence.large_mul"]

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


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=ROOT.parent/'Lean/.lake/packages')
    packages=ap.parse_args().packages.resolve(strict=True)
    libraries=[]
    for name,rev in PINS.items():
        folder=packages/name
        assert subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()==rev,name
        lib=folder/'.lake/build/lib/lean'
        if not lib.is_dir():
            assert name=='Cli'
            continue
        assert all(not (lib/(m+'.olean')).exists() for m in MODULES)
        libraries.append(lib)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='reselect_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name+'.lean'
            path=ROOT.parent/'Slope' if name in PARENTS else ROOT
            body=(path/rel).read_bytes()
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',name+'.olean',rel],dest,env)
            if name=='ReselectAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh ReselectAudit',flush=True)
        print(run([checker,'--verbose','--fresh','ReselectAudit'],dest,env).strip(),flush=True)
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
