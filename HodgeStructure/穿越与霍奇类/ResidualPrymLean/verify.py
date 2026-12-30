"""Local kernel audit of the matrix identities and finite fields for residual Prym lifting."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=["PrymLie.Surface","PrymLie.Shear","PrymLie.Correct","PrymLie.Trace","PrymLie.Fields","PrymLie.Add","PrymLie.Quartic","PrymLie.Audit"]
AUDITED=["PrymLie.commutator_value","PrymLie.primitive_parameter","PrymLie.residual_summand","PrymLie.successive_parameter","PrymLie.parameter_power","PrymLie.shear_plus","PrymLie.shear_minus","PrymLie.extract","PrymLie.doubled_commutator","PrymLie.unit_projection","PrymLie.pair_shift","PrymLie.two_coeff","PrymLie.cocycle_weights","PrymLie.correction","PrymLie.correction_inverse","PrymLie.pairing","PrymLie.two_shears","PrymLie.requested_shear","PrymLie.nearby","PrymLie.affine_mul","PrymLie.affine_pow_four","PrymLie.affine_inverse","PrymLie.projective_difference","PrymLie.normalized_trace","PrymLie.trace_detect","PrymLie.poly","PrymLie.evalPair","PrymLie.legPlus","PrymLie.summands","PrymLie.D7","PrymLie.D11","PrymLie.firstCount","PrymLie.secondCount","PrymLie.small_fields","PrymLie.next_fields","PrymLie.jac","PrymLie.coeff","PrymLie.field_cert","PrymLie.UV","PrymLie.Cubic","PrymLie.congruent","PrymLie.uval","PrymLie.cval","PrymLie.addCheck","PrymLie.U1","PrymLie.U2","PrymLie.U4","PrymLie.U5","PrymLie.U10","PrymLie.U20","PrymLie.U40","PrymLie.U9","PrymLie.U18","PrymLie.U36","PrymLie.low_table","PrymLie.high_table","PrymLie.table_suffices","PrymLie.quartic","PrymLie.substitute","PrymLie.discriminant","PrymLie.A7","PrymLie.B7","PrymLie.C7","PrymLie.A11","PrymLie.B11","PrymLie.C11","PrymLie.node","PrymLie.quartic_seven","PrymLie.quartic_eleven","PrymLie.base_fields","PrymLie.sylow"]

def run(cmd, cwd, env):
    # Optional local guard before each compiler or kernel process on Windows.
    if os.name=='nt' and os.getenv('PRYM_LIE_LOCAL_GUARD')=='1':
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
    assert len(set(wants)) == len(wants) == 15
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
    with tempfile.TemporaryDirectory(prefix='pxm_',dir=ROOT) as tmp:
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
            if name!='PrymLie.Audit':
                source_decls.extend('PrymLie.'+x for x in re.findall(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def|abbrev|inductive|structure) ([_A-Za-z0-9]+)',body.decode(),re.M))
            else:
                assert source_decls == AUDITED
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='PrymLie.Audit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose','PrymLie'],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh PrymLie.Audit',flush=True)
        print(run([checker,'--verbose','--fresh','PrymLie.Audit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
