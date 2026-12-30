"""Replay quadratic contact and its application to the 1024-dimensional Clifford table.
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
PARENTS={"MotionBlock": "Motion", "MotionFirst": "Motion", "MotionLinear": "Motion", "MotionRank": "Motion", "MotionCover": "Motion", "MotionBin": "Motion", "MotionSign": "Motion", "MotionTable": "Motion", "MotionFrame": "Motion", "MotionSkew": "Motion", "MotionLine": "Motion", "MotionPencil": "Motion"}
MODULES=["MotionBlock", "MotionFirst", "MotionLinear", "MotionRank", "MotionCover", "MotionBin", "MotionSign", "MotionTable", "MotionFrame", "MotionSkew", "MotionLine", "MotionPencil", "TiltLine", "TiltRadical", "TiltPair", "TiltBalance", "TiltColumns", "TiltHeight", "TiltSharp", "TiltRecovery", "TiltSpanning", "TiltMove", "TiltCentral", "TiltFrame", "TiltMarked", "TiltAudit"]
AUDITED=["TiltChoice.polarize", "TiltChoice.local_coeff", "TiltChoice.all_lines", "TiltChoice.full_nonneg", "TiltChoice.radical", "TiltChoice.worldwide", "TiltChoice.single_value", "TiltChoice.cross_zero", "TiltChoice.diagonal_nonneg", "TiltChoice.by_trace", "TiltChoice.by_one", "TiltChoice.symmetric", "TiltChoice.diag_entry", "TiltChoice.transposed", "TiltChoice.shaped", "TiltChoice.cost_trace", "TiltChoice.near", "TiltChoice.at_mark", "TiltChoice.at_axis", "TiltChoice.at_most", "TiltChoice.balanced", "TiltChoice.two_traces", "TiltChoice.to_integer", "TiltChoice.symmetry", "TiltChoice.int_nonneg", "TiltChoice.int_row", "TiltChoice.first_nonzero", "TiltChoice.tail_zero", "TiltChoice.cancel_power", "TiltChoice.leading", "TiltChoice.leading_square", "TiltChoice.another", "TiltChoice.trace_floor", "TiltChoice.rigidity", "TiltChoice.symmetric_screen", "TiltChoice.trace_screen", "TiltChoice.real_screen", "TiltChoice.cost_screen", "TiltChoice.sharp", "TiltChoice.sharp_threshold", "TiltChoice.discrete_value", "TiltChoice.at_base", "TiltChoice.one_value", "TiltChoice.physical", "TiltChoice.last_all", "TiltChoice.axis_ask", "TiltChoice.bit_kronecker", "TiltChoice.full_bits", "TiltChoice.generator", "TiltChoice.compose", "TiltChoice.zero_response", "TiltChoice.every", "TiltChoice.diagonal", "TiltChoice.vanishes", "TiltChoice.centralizer", "TiltChoice.commute_form", "TiltChoice.commute_word", "TiltChoice.common_scalar", "TiltChoice.unique_ratio", "TiltChoice.from_tilt", "TiltChoice.agree", "TiltChoice.one_per_axis", "TiltChoice.hol_nonzero", "TiltChoice.from_null", "TiltChoice.marked"]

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
    assert len(set(wants)) == len(wants) == 93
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
    with tempfile.TemporaryDirectory(prefix='tilt_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT.parent/PARENTS[name]/rel).read_bytes() if name in PARENTS else (ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='TiltAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh TiltAudit',flush=True)
        print(run([checker,'--verbose','--fresh','TiltAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
