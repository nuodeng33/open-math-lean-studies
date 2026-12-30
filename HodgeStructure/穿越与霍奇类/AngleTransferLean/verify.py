"""Local kernel audit of the simultaneous alignment, period and covering formulas."""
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
MODULES=["BoundedAlignment.Survey","BoundedAlignment.Moves","BoundedAlignment.Profiles","BoundedAlignment.Separation","BoundedAlignment.Degrees","BoundedAlignment.Quartic","BoundedAlignment.Schwarz","BoundedAlignment.Weight","BoundedAlignment.Audit"]
AUDITED=["BoundedAlignment.Word","BoundedAlignment.canonical","BoundedAlignment.reading","BoundedAlignment.active","BoundedAlignment.tag","BoundedAlignment.signs","BoundedAlignment.compareAt","BoundedAlignment.lineOK","BoundedAlignment.factor_mod","BoundedAlignment.reading_mod","BoundedAlignment.line_all","BoundedAlignment.compatible","BoundedAlignment.probes","BoundedAlignment.same_tag","BoundedAlignment.Mark","BoundedAlignment.Route","BoundedAlignment.insertNat","BoundedAlignment.repr","BoundedAlignment.X","BoundedAlignment.Z","BoundedAlignment.good","BoundedAlignment.basic","BoundedAlignment.relay","BoundedAlignment.shortcut","BoundedAlignment.allowed","BoundedAlignment.no_twist","BoundedAlignment.weight","BoundedAlignment.pathOK","BoundedAlignment.cost","BoundedAlignment.terminal","BoundedAlignment.Chain","BoundedAlignment.path_sound","BoundedAlignment.Certificate","BoundedAlignment.Frame","BoundedAlignment.goodRow","BoundedAlignment.reaches","BoundedAlignment.row_sound","BoundedAlignment.target","BoundedAlignment.labels","BoundedAlignment.population","BoundedAlignment.certified","BoundedAlignment.population_size","BoundedAlignment.pointwise","BoundedAlignment.simultaneous","BoundedAlignment.clock","BoundedAlignment.joint","BoundedAlignment.approved","BoundedAlignment.inspected","BoundedAlignment.joint_tag","BoundedAlignment.active_target","BoundedAlignment.four_bits","BoundedAlignment.uniform","BoundedAlignment.samples","BoundedAlignment.targets","BoundedAlignment.witnesses","BoundedAlignment.minimum_size","BoundedAlignment.three_impossible","BoundedAlignment.insert_perm","BoundedAlignment.reorder","BoundedAlignment.repr_perm","BoundedAlignment.branch_count","BoundedAlignment.two_fibers","BoundedAlignment.degree_list","BoundedAlignment.quarter","BoundedAlignment.one_choice","BoundedAlignment.mid","BoundedAlignment.discriminant","BoundedAlignment.cubic_branch","BoundedAlignment.collision","BoundedAlignment.regular","BoundedAlignment.ratio","BoundedAlignment.rigidity","BoundedAlignment.middle","BoundedAlignment.product_change","BoundedAlignment.dickson","BoundedAlignment.abelian_surface","BoundedAlignment.schwarz","BoundedAlignment.reference","BoundedAlignment.invariant","BoundedAlignment.base_change","BoundedAlignment.scalar_change","BoundedAlignment.recover","BoundedAlignment.descend","BoundedAlignment.pole_coefficient","BoundedAlignment.branch_angle","BoundedAlignment.scaled","BoundedAlignment.excess","BoundedAlignment.factor_excess","BoundedAlignment.inactive","BoundedAlignment.active_two","BoundedAlignment.doubled_split","BoundedAlignment.m_bounds","BoundedAlignment.static_limit"]

def run(cmd, cwd, env):
    # Optional local guard before each compiler or kernel process on Windows.
    if os.name=='nt' and os.getenv('BOUNDED_ALIGNMENT_LOCAL_GUARD')=='1':
        from ctypes import Structure, WinDLL, c_uint32 as D, c_size_t as S, byref, sizeof, WinError, get_last_error
        class Info(Structure):
            _fields_=[('cb',D),('commit',S),('limit',S),('peak',S),('total',S),('free',S),('cache',S),('ktot',S),('kp',S),('knp',S),('page',S),('h',D),('p',D),('t',D)]
        ps=WinDLL('psapi',use_last_error=True)
        mem=Info()
        if not ps.GetPerformanceInfo(byref(mem),sizeof(mem)):
            raise WinError(get_last_error())
        ram=mem.free*mem.page
        avail=(mem.limit-mem.commit)*mem.page
        if ram<=5*2**30 or avail<8*2**30:
            print('GATED')
            raise SystemExit(7)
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
    assert len(set(wants)) == len(wants) == 26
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
    assert 'commit 6be762c4573d467cf3159beda61a8e74cc269a36' in version
    assert (ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.1'
    print(version)
    with tempfile.TemporaryDirectory(prefix='bna_',dir=ROOT) as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        source_decls=[]
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            if name!='BoundedAlignment.Audit':
                source_decls.extend('BoundedAlignment.'+x for x in re.findall(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def|abbrev|inductive) ([_A-Za-z0-9]+)',body.decode(),re.M))
            else:
                assert source_decls == AUDITED
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='BoundedAlignment.Audit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose','BoundedAlignment'],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh BoundedAlignment.Audit',flush=True)
        print(run([checker,'--verbose','--fresh','BoundedAlignment.Audit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
