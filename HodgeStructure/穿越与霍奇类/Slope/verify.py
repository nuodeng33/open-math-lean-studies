"""Rational slope and a recurrent maximal coefficient layer for a fixed integral series.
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
MODULES=["SlopeData","SlopeShift","SlopeAdvance","SlopeExact","SlopeTop","SlopeLine","SlopeOrder","SlopeWeight","SlopeFace","SlopeRegular","SlopeFinite","SlopeDerivation","SlopeRelation","SlopeThreshold","SlopeEquation","SlopeRoot","SlopeComplete","SlopeLaurent","SlopeExample","SlopeDelayed","SlopeAudit"]
AUDITED=["PoleSequence.large_mul","PoleSequence.ceiling_exists","PoleSequence.Ceiling.record","PoleSequence.left_margin","PoleSequence.last_min","PoleSequence.forward","PoleSequence.advance_record","PoleSequence.build_slope","PoleSequence.intervals","PoleSequence.Advances.le","PoleSequence.exact_slope","PoleSequence.deficit_value","PoleSequence.deficit_order","PoleSequence.strict","PoleSequence.top_record","PoleSequence.stable","PoleSequence.max_window","PoleSequence.jump_units","PoleSequence.weighted_cap","PoleSequence.line_of_stable","PoleSequence.rigid","PoleSequence.OrderFn.ge_zero","PoleSequence.OrderFn.ge_down","PoleSequence.OrderFn.ge_sum","PoleSequence.OrderFn.plus","PoleSequence.OrderFn.times","PoleSequence.OrderFn.const","PoleSequence.OrderFn.one","PoleSequence.OrderFn.minus","PoleSequence.OrderFn.floor","PoleSequence.OrderFn.active","PoleSequence.OrderFn.unique_min","PoleSequence.OrderFn.monotone_height","PoleSequence.OrderFn.higher","PoleSequence.OrderFn.weight_sum","PoleSequence.OrderFn.weight_mul","PoleSequence.OrderFn.mul_bound","PoleSequence.OrderFn.bound_one","PoleSequence.OrderFn.power_bound","PoleSequence.OrderFn.sum_bound","PoleSequence.OrderFn.before","PoleSequence.OrderFn.multiply","PoleSequence.OrderFn.power_face","PoleSequence.OrderFn.no_face","PoleSequence.OrderFn.price_bound","PoleSequence.OrderFn.positive_never_largest","PoleSequence.OrderFn.constant_mem","PoleSequence.euler_coeff","PoleSequence.iter_coeff","PoleSequence.OrderFn.regular_euler","PoleSequence.OrderFn.integral","PoleSequence.evaluated","PoleSequence.separable_equation","PoleSequence.chain_part","PoleSequence.acts","PoleSequence.iterates","PoleSequence.multiplier","PoleSequence.equation","PoleSequence.series_charZero","PoleSequence.OrderFn.equation","PoleSequence.OrderFn.undisturbed","PoleSequence.OrderFn.tail","PoleSequence.OrderFn.threshold","PoleSequence.value","PoleSequence.some_active","PoleSequence.coefficients","PoleSequence.OrderFn.at_nat","PoleSequence.OrderFn.pol_reg","PoleSequence.OrderFn.recurrence","PoleSequence.OrderFn.rigidity","PoleSequence.Balance.linear","PoleSequence.OrderFn.pow_order","PoleSequence.OrderFn.center_ge","PoleSequence.OrderFn.starting","PoleSequence.OrderFn.linear","PoleSequence.OrderFn.root_line","PoleSequence.laurent_charZero","PoleSequence.fixed_window","PoleSequence.Delayed.positive","PoleSequence.Delayed.combine","PoleSequence.Delayed.recursion","PoleSequence.Delayed.quadratic","PoleSequence.Delayed.delayed_eq","PoleSequence.Delayed.coefficient","PoleSequence.Delayed.real_example","PoleSequence.Delayed.price","PoleSequence.Delayed.dark","PoleSequence.Delayed.despite"]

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
    with tempfile.TemporaryDirectory(prefix='slope_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name+'.lean'
            body=(ROOT/rel).read_bytes()
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',name+'.olean',rel],dest,env)
            if name=='SlopeAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh SlopeAudit',flush=True)
        print(run([checker,'--verbose','--fresh','SlopeAudit'],dest,env).strip(),flush=True)
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
