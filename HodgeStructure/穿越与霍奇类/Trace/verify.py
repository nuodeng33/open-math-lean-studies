"""From local matrix jets to the pole window. Build every study file
from source, including the seven shared modules in the sibling Window folder.
The prebuilt third-party packages must be present. Replay includes imports.
Use Python 3.10+ with assertions on.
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
PARENTS=["WindowCore","WindowSpectrum","WindowTrace","HermiteJets","HermiteEval","HermiteUnique","HermitePole"]
MODULES=PARENTS+["TraceScalar","TraceCoeff","TraceJet","TraceClear","TraceDetect","TraceLocal","TraceWindow","TraceFormula","TraceRank","TraceInput","TraceAudit"]
AUDITED=["TraceCost.line_degree","TraceCost.scalar_short","TraceCost.scalar_mod","TraceCost.scalar_jets","TraceCost.reflect_div","TraceCost.reflect_neg","TraceCost.flip_degree","TraceCost.reflection","TraceCost.scalar_upper","TraceCost.scalar_derivative","TraceCost.scalar_degree","TraceCost.scalar_lead","TraceCost.scalar_eval","TraceCost.first","TraceCost.last","TraceCost.blend","TraceCost.endpoints","TraceCost.hermite_lead","TraceCost.binomial_law","TraceCost.rectangular","TraceCost.rectangular_trace","TraceCost.anti_power","TraceCost.anti_trace","TraceCost.sq_first","TraceCost.top_pow","TraceCost.top_trace","TraceCost.map_scale","TraceCost.map_trace","TraceCost.cleared_poly","TraceCost.num_boundary","TraceCost.num_clear","TraceCost.field_action","TraceCost.numerator_value","TraceCost.numerator_ne","TraceCost.clears_double","TraceCost.clears_half","TraceCost.Data.numerator","TraceCost.Data.upper","TraceCost.Data.lower","TraceCost.Data.least","TraceCost.Data.more","TraceCost.uniform_upper","TraceCost.local_window","TraceCost.local_dimension","TraceCost.joint_bounds","TraceCost.must_be_nilpotent","TraceCost.double_cancel","TraceCost.Data.boundary","TraceCost.Data.formula","TraceCost.same_trace","TraceCost.correct_rank","TraceCost.corrected","TraceCost.Input.error","TraceCost.Input.boundary_formula","TraceCost.Input.bounds","OrderWindow.shifted_injective","OrderWindow.pole_window","AffineLift.hermite_degree","AffineLift.unique_correction","AffineLift.boundary"]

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
    with tempfile.TemporaryDirectory(prefix='lift_trace_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name+'.lean'
            path=(ROOT.parent/'Window' if name in PARENTS else ROOT)
            body=(path/rel).read_bytes()
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',name+'.olean',rel],dest,env)
            if name=='TraceAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh TraceAudit',flush=True)
        print(run([checker,'--verbose','--fresh','TraceAudit'],dest,env).strip(),flush=True)
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
