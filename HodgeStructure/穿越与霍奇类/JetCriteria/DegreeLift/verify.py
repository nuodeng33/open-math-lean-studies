"""DegreeLift - arithmetic verification of MMRV v2 Conjecture 4.1."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=["DegreeLiftMark","DegreeLiftWords","DegreeLiftDetector","DegreeLiftWitness","DegreeLiftCentre","DegreeLiftShort","DegreeLiftAudit"]
AUDITED=["DegreeLift.mark_scale","DegreeLift.mark_mod","DegreeLift.mark_unit","DegreeLift.mark_neg","DegreeLift.mark_half","DegreeLift.prime_coprime_three","DegreeLift.mark_pow","DegreeLift.mark_root","DegreeLift.mark_origin","DegreeLift.marked_triple","DegreeLift.marked_unique","DegreeLift.eval_zero","DegreeLift.eval_add","DegreeLift.eval_neg","DegreeLift.eval_sub","DegreeLift.eval_ext","DegreeLift.lift_letter","DegreeLift.letter_eq_iff","DegreeLift.tuple_in_level","DegreeLift.least_nat","DegreeLift.minimum_spec","DegreeLift.hit","DegreeLift.miss","DegreeLift.same_mark","DegreeLift.pass_add","DegreeLift.pass_span","DegreeLift.pass_linear","DegreeLift.tuple_append","DegreeLift.step_first","DegreeLift.count_none","DegreeLift.count_one","DegreeLift.count_all","DegreeLift.pass_standard_word","DegreeLift.pass_standard_gen","DegreeLift.pass_usual_at","DegreeLift.pass_usual_any","DegreeLift.alpha_balanced","DegreeLift.alpha_scaled","DegreeLift.alpha_hodge","DegreeLift.alpha_odd","DegreeLift.alpha_exceptional","DegreeLift.alpha_any_exceptional","DegreeLift.alpha_three","DegreeLift.alpha_le_three","DegreeLift.usual_at_any","DegreeLift.alpha_lift_three","DegreeLift.alpha_lift_le_three","DegreeLift.witness_family","DegreeLift.lower_bound_on_twelve","DegreeLift.unbounded_exceptional","DegreeLift.no_finite_fibres","DegreeLift.not_conjecture41","DegreeLift.centre_lift","DegreeLift.centre_reduce","DegreeLift.root_weights","DegreeLift.periodic_add","DegreeLift.periodic_span","DegreeLift.periodic_linear","DegreeLift.odd_or_two","DegreeLift.last_weight","DegreeLift.periodic_standard","DegreeLift.periodic_usual","DegreeLift.tuple_centre","DegreeLift.weight_sum","DegreeLift.hodge_periodic","DegreeLift.periodic_difference","DegreeLift.periodic_multiple","DegreeLift.short_weight","DegreeLift.short_linear","DegreeLift.in_level_add","DegreeLift.of_short_at","DegreeLift.has_rep_self","DegreeLift.general_lower","DegreeLift.alpha_level_exact","DegreeLift.alpha_lift_exact","DegreeLift.exact_min_on_multiples"]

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
    libraries=[]
    assert set(p.stem for p in ROOT.glob('*.lean')) == set(MODULES)
    print('No external Lean packages. Standard Lean 4.37.1 environment only.')
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='degree_lift_', dir=ROOT) as tmp:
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
            if name=='DegreeLiftAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh DegreeLiftAudit',flush=True)
        print(run([checker,'--verbose','--fresh','DegreeLiftAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
