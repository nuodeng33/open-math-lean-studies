"""Reconstruct powers of Lefschetz inverses from a tilted diagonal equation on rational strings.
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
MODULES=["TiltInverseSeed", "TiltInverseSeries", "TiltInverseReverse", "TiltInverseScalar", "TiltInversePair", "TiltInverseNoRoot", "TiltInverseActive", "TiltInverseTriple", "TiltInverseExact", "TiltInverseJoint", "TiltInverseOperator", "TiltInverseFalling", "TiltInverseNonzero", "TiltInverseOne", "TiltInverseMany", "TiltInverseOver", "TiltInverseExtend", "TiltInverseInvert", "TiltInverseDirect", "TiltInverseReadback", "TiltInverseDiff", "TiltInverseDyn", "TiltInverseLead", "TiltInverseLeaf", "TiltInverseZeros", "TiltInverseBound", "TiltInverseFormula", "TiltInverseModel", "TiltInverseMist", "TiltInverseProve", "TiltInverseFromEq", "TiltInverseFromPair", "TiltInverseFinal", "TiltInverseComplete", "TiltInverseAudit"]
AUDITED=["TiltInverse.start", "TiltInverse.finish", "TiltInverse.denom", "TiltInverse.raw", "TiltInverse.step", "TiltInverse.reversed_top", "TiltInverse.if_zero", "TiltInverse.two_gaps", "TiltInverse.both", "TiltInverse.different", "TiltInverse.one_weight", "TiltInverse.good_tilt", "TiltInverse.q_three", "TiltInverse.positive", "TiltInverse.positive_tilt", "TiltInverse.fixed_recursion", "TiltInverse.triple_size", "TiltInverse.boundary_ineq", "TiltInverse.third_raw", "TiltInverse.every_step", "TiltInverse.two_fails", "TiltInverse.down_square", "TiltInverse.adj_step", "TiltInverse.with_adj", "TiltInverse.triple_chain", "TiltInverse.all_chains", "TiltInverse.many_steps", "TiltInverse.eigen", "TiltInverse.improve_mem", "TiltInverse.keep", "TiltInverse.add_new", "TiltInverse.interpolate", "TiltInverse.on_span", "TiltInverse.poly_inverse", "TiltInverse.low_inverse", "TiltInverse.also_high", "TiltInverse.obtain_inverse", "TiltInverse.inverse_three", "TiltInverse.inverse_tilt", "TiltInverse.diff_geometric", "TiltInverse.expand", "TiltInverse.first_zero", "TiltInverse.next_zero", "TiltInverse.unique_chain", "TiltInverse.scaled_power", "TiltInverse.scaled_sees", "TiltInverse.observed", "TiltInverse.difference", "TiltInverse.predicted_zero", "TiltInverse.predicted_one", "TiltInverse.upper_zero", "TiltInverse.upper_out", "TiltInverse.predicted_shift", "TiltInverse.reference", "TiltInverse.force", "TiltInverse.force_step", "TiltInverse.third_lowers", "TiltInverse.safe_inv", "TiltInverse.swap_coeff", "TiltInverse.swap_step", "TiltInverse.combined", "TiltInverse.single_class", "TiltInverse.two_classes", "TiltInverse.reverse_relation", "TiltInverse.every_tilt"]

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
    assert len(set(wants)) == len(wants) == 113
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
    with tempfile.TemporaryDirectory(prefix='tiltinverse_') as tmp:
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
            if name=='TiltInverseAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh TiltInverseAudit',flush=True)
        print(run([checker,'--verbose','--fresh','TiltInverseAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
