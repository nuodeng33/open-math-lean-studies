"""Irreducible balanced words of superexponential length from two explicit prime cyclic sign tables.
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
MODULES=["LegendreGridCharacter", "LegendreGridCorrelation", "LegendreGridSigns", "LegendreGridCircuits", "LegendreGridProduct", "LegendreGridForm", "LegendreGridLower", "LegendreGridFixed", "LegendreGridScale", "LegendreGridCoerce", "LegendreGridShift", "LegendreGridCodes", "LegendreGridMinors", "LegendreGridFactor", "LegendreGridPrice", "LegendreGridWitness", "LegendreGridRigid", "LegendreGridLetters", "LegendreGridEnd", "LegendreGridAudit"]
AUDITED=["LegendreGrid.chi_zero", "LegendreGrid.chi_one", "LegendreGrid.sign_of", "LegendreGrid.norm_of", "LegendreGrid.chi_mul", "LegendreGrid.chi_shift", "LegendreGrid.chi_sum", "LegendreGrid.ratio_value", "LegendreGrid.two_sums", "LegendreGrid.first_sign", "LegendreGrid.second_sign", "LegendreGrid.gram", "LegendreGrid.grid_t", "LegendreGrid.zero_sum", "LegendreGrid.zero_right", "LegendreGrid.ones_t", "LegendreGrid.zero_left", "LegendreGrid.rot_right", "LegendreGrid.rot_left", "LegendreGrid.ortho", "LegendreGrid.commute", "LegendreGrid.grid_sq", "LegendreGrid.ones_sq", "LegendreGrid.rot_ones", "LegendreGrid.first_ones", "LegendreGrid.first_shift", "LegendreGrid.difference_sq", "LegendreGrid.relation", "LegendreGrid.floor_det", "LegendreGrid.split_square", "LegendreGrid.shift_cost", "LegendreGrid.completed", "LegendreGrid.all_det", "LegendreGrid.dense", "LegendreGrid.split_det", "LegendreGrid.lower_matrix", "LegendreGrid.cast_det", "LegendreGrid.cast_transpose", "LegendreGrid.cast_mul_self", "LegendreGrid.cast_ones", "LegendreGrid.cast_scalar", "LegendreGrid.matrix_bound", "LegendreGrid.volume", "LegendreGrid.regular", "LegendreGrid.twice", "LegendreGrid.shifted", "LegendreGrid.mate_col", "LegendreGrid.pos_val", "LegendreGrid.short_col", "LegendreGrid.same_nat", "LegendreGrid.top_corner", "LegendreGrid.product_diag", "LegendreGrid.upper_dvd", "LegendreGrid.square_dvd", "LegendreGrid.odd_char", "LegendreGrid.long_price", "LegendreGrid.determinant_test", "LegendreGrid.some_cost", "LegendreGrid.unique_vector", "LegendreGrid.shortest", "LegendreGrid.cost_growth", "LegendreGrid.sign_back", "LegendreGrid.sign_inj", "LegendreGrid.entries", "LegendreGrid.read_table", "LegendreGrid.full_solution", "LegendreGrid.forced_vector", "LegendreGrid.no_piece", "LegendreGrid.obstruction"]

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
    assert len(set(wants)) == len(wants) == 89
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
    with tempfile.TemporaryDirectory(prefix='legendregrid_') as tmp:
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
            if name=='LegendreGridAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh LegendreGridAudit',flush=True)
        print(run([checker,'--verbose','--fresh','LegendreGridAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
