"""Synchronized period paths and the monograph's simultaneous minimum.
Supply a local clone containing the pinned book commit and prebuilt packages.
Local sources, including all book dependencies, are rebuilt in a clean directory.
Use Python 3.10+ with assertions enabled.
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
REV = 'fe18309ba63388af480aa1ebd3190139ce9bdd05'
MATH = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
UPSTREAM = ["Basic","MenuError","FiniteCover","OpenLocus","Components","Presentation","StableCore/Glaeser","NormRobustness","StableCore/CoreEquivalence"]
PREFIX = 'StructureCompetition/Lean/'
def pinned(repo):
    for module in UPSTREAM:
        f = 'StructureCompetition/' + module + '.lean'
        b = subprocess.check_output(['git','-C',str(repo),'show',REV+':'+PREFIX+f])
        yield f, b


BOOK=['StructureCompetition.'+s.replace('/','.') for s in UPSTREAM]
PARENTS=["PeriodLabel","PeriodWinding","PeriodBetti"]
PATH_SHA256={
    "PeriodLabel":"214d842eff0bd18e2e9c8332042e9bbe7452cbf191002182e7523bbf5e8780a8",
    "PeriodWinding":"ac5e2ec0abb28d47091bec026991ed605357869883217411ecca5e242dc54cfa",
    "PeriodBetti":"7bfcf048422a2ac17814d39047a7217626643af800fe146cee192d26467337d6",
}


MODULES=BOOK+PARENTS+["MenuFrame","MenuComponents","MenuScore","MenuMinimum","MenuBridge","MenuFinite","MenuAudit"]
AUDITED=["PeriodMenu.slice_output","PeriodMenu.test_nonempty","PeriodMenu.rows_nonempty","PeriodMenu.cont_frame","PeriodMenu.test_compact","PeriodMenu.out_injective","PeriodMenu.same_time","PeriodMenu.dislocated","PeriodMenu.row_distance","PeriodMenu.out_cont","PeriodMenu.slice_connected","PeriodMenu.one_slice","PeriodMenu.out_closed","PeriodMenu.robust_all","PeriodMenu.stable_all","PeriodMenu.label_of_part","PeriodMenu.robust_label","PeriodMenu.stable_label","PeriodMenu.menu_score","PeriodMenu.row_width","PeriodMenu.partition","PeriodMenu.robust_price","PeriodMenu.stable_price","PeriodMenu.adaptive_price","PeriodMenu.adaptive_equal","PeriodMenu.adaptive_bound","PeriodMenu.minimum","PeriodMenu.singleton_price","PeriodMenu.fixed_price","PeriodMenu.prices_of_hits","PeriodMenu.closed_paths","PeriodMenu.Prices.advantage","PeriodMenu.catalogue_cont","PeriodMenu.goal_cont","PeriodMenu.any_choice","PeriodMenu.additive_bridge","PeriodMenu.finite_bridge"]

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
    assert len(set(wants)) == len(wants) == 55
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,required=True)
    ap.add_argument('--repo',type=Path,default=ROOT.parents[2])
    ap.add_argument('--path-lean',type=Path,default=ROOT.parent/'PathLean')
    args=ap.parse_args()
    packages=args.packages.resolve(strict=True)
    repo=args.repo.resolve(strict=True)
    sources={f[:-5].replace('/','.'):b for f,b in pinned(repo)}
    assert set(sources)==set(BOOK)
    print('monograph',REV,flush=True)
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
    with tempfile.TemporaryDirectory(prefix='period_menu_', dir=ROOT) as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            if name in sources:
                body=sources[name]
            elif name in PARENTS:
                body=(args.path_lean/rel).read_bytes().replace(b'\r\n',b'\n')
                assert sha256(body).hexdigest()==PATH_SHA256[name],name
            else:
                body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='MenuAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh MenuAudit',flush=True)
        print(run([checker,'--verbose','--fresh','MenuAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
