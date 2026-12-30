"""Local kernel audit of the finite trace and signed-digit algebra for marked cyclic covers."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=["BranchMoment.Moment","BranchMoment.Recover","BranchMoment.Sums","BranchMoment.Table","BranchMoment.Digits","BranchMoment.Three","BranchMoment.Audit"]
AUDITED=["BranchMoment.form","BranchMoment.first","BranchMoment.second","BranchMoment.moments","BranchMoment.axis_x","BranchMoment.axis_y","BranchMoment.axis_sum","BranchMoment.form_det","BranchMoment.disc","BranchMoment.trace_lift","BranchMoment.commute_det","BranchMoment.cm_obstruction","BranchMoment.sameLabels","BranchMoment.sign_pair","BranchMoment.recover","BranchMoment.radical","BranchMoment.kernel","BranchMoment.total","BranchMoment.lin","BranchMoment.quad","BranchMoment.three","BranchMoment.combo","BranchMoment.known","BranchMoment.count","BranchMoment.pair_row","BranchMoment.pair_matrix","BranchMoment.doubled","BranchMoment.trace_coeff","BranchMoment.invert","BranchMoment.rescale","BranchMoment.pairWitness","BranchMoment.pair_eval","BranchMoment.logTable","BranchMoment.log_eval","BranchMoment.reading","BranchMoment.from_reading","BranchMoment.keyed","BranchMoment.read","BranchMoment.short","BranchMoment.bounded","BranchMoment.leading","BranchMoment.far","BranchMoment.gap","BranchMoment.active_digit","BranchMoment.all_embeddings","BranchMoment.points","BranchMoment.checkOne","BranchMoment.diffSquare","BranchMoment.casesThree","BranchMoment.checkedThree","BranchMoment.low_checked","BranchMoment.low_cases","BranchMoment.j_conversion"]

def run(cmd, cwd, env):
    # Optional local guard before each compiler or kernel process on Windows.
    if os.name=='nt' and os.getenv('BRANCH_MOMENT_LOCAL_GUARD')=='1':
        from ctypes import Structure, WinDLL, c_uint32 as D, c_size_t as S, byref, sizeof, WinError, get_last_error
        class Info(Structure):
            _fields_=[('cb',D),('commit',S),('limit',S),('peak',S),('total',S),('free',S),('cache',S),('ktot',S),('kp',S),('knp',S),('page',S),('h',D),('p',D),('t',D)]
        ps=WinDLL('psapi',use_last_error=True)
        mem=Info()
        import time
        for attempt in range(121):
            if not ps.GetPerformanceInfo(byref(mem),sizeof(mem)):
                raise WinError(get_last_error())
            if mem.free*mem.page>5*2**30 and (mem.limit-mem.commit)*mem.page>=8*2**30:
                break
            if attempt==120:
                raise SystemExit('GATED')
            time.sleep(1)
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
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    assert 'commit 6be762c4573d467cf3159beda61a8e74cc269a36' in version
    assert (ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.1'
    print(version)
    with tempfile.TemporaryDirectory(prefix='brm_',dir=ROOT) as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        source_decls=[]
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            if name!='BranchMoment.Audit':
                source_decls.extend('BranchMoment.'+x for x in re.findall(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def|abbrev|inductive) ([_A-Za-z0-9]+)',body.decode(),re.M))
            else:
                assert source_decls == AUDITED
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='BranchMoment.Audit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose','BranchMoment'],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh BranchMoment.Audit',flush=True)
        print(run([checker,'--verbose','--fresh','BranchMoment.Audit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
