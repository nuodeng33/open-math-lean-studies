"""Exact divisor and maximum budgets for symmetric integral matrices with prescribed column lattice. Sharp rank-one test and uniform coverage.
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
MODULES=["SheetsSection", "SheetsColumns", "SheetsPair", "SheetsReduction", "SheetsDescent", "SheetsSpan", "SheetsFrame", "SheetsFactors", "SheetsScalar", "SheetsLevel", "SheetsOrder", "SheetsCoprime", "SheetsBudget", "SheetsPeriod", "SheetsProbe", "SheetsSharp", "SheetsAudit"]
AUDITED=["IntegralSheets.partial_section", "IntegralSheets.partial_matrix", "IntegralSheets.lift_matrix", "IntegralSheets.project", "IntegralSheets.blend_eq", "IntegralSheets.two_columns", "IntegralSheets.linearly", "IntegralSheets.columns_prod", "IntegralSheets.half_mem", "IntegralSheets.full_sum", "IntegralSheets.regroup", "IntegralSheets.quotient", "IntegralSheets.step", "IntegralSheets.pass", "IntegralSheets.descend", "IntegralSheets.generate", "IntegralSheets.on_plane", "IntegralSheets.inside", "IntegralSheets.receives", "IntegralSheets.fill", "IntegralSheets.low", "IntegralSheets.using_basis", "IntegralSheets.make_frame", "IntegralSheets.cancel_frame", "IntegralSheets.coefficient", "IntegralSheets.sandwich_square", "IntegralSheets.change_frame", "IntegralSheets.divisible", "IntegralSheets.initial", "IntegralSheets.test_columns", "IntegralSheets.remove_int", "IntegralSheets.remove_factor", "IntegralSheets.square_scale", "IntegralSheets.turn", "IntegralSheets.transfer", "IntegralSheets.cap", "IntegralSheets.exact_level", "IntegralSheets.live", "IntegralSheets.single_divides", "IntegralSheets.can_see", "IntegralSheets.primary", "IntegralSheets.multiple", "IntegralSheets.membership", "IntegralSheets.bounded", "IntegralSheets.combine", "IntegralSheets.cut", "IntegralSheets.separate", "IntegralSheets.covers", "IntegralSheets.shared", "IntegralSheets.budget", "IntegralSheets.all_classes", "IntegralSheets.divides", "IntegralSheets.exact_time", "IntegralSheets.indivisible", "IntegralSheets.cancel_both", "IntegralSheets.factor_on_frame", "IntegralSheets.minimal", "IntegralSheets.sharp", "IntegralSheets.universal_limit"]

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
    assert len(set(wants)) == len(wants) == 73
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
    with tempfile.TemporaryDirectory(prefix='sheets_') as tmp:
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
            if name=='SheetsAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh SheetsAudit',flush=True)
        print(run([checker,'--verbose','--fresh','SheetsAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
