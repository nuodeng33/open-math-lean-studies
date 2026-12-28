"""One environment for the adaptive sampling results, Gram, Cycle and the book.
Run verify.py in an ordinary clone with Python 3.10+ and assertions enabled.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import importlib.util
import os
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Re-run without -O.')
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
STUDY = HERE.parent



def read_helper(path):
    desc = importlib.util.spec_from_file_location(path.parent.name, path)
    module = importlib.util.module_from_spec(desc)
    desc.loader.exec_module(module)
    return module


shared = read_helper(STUDY.parent / 'ProofPaths' / 'verify.py')
gram = shared.gram
real = shared.spec('Real')
COMMAND = gram.run
MODULES = ["DynamicStart","DynamicDouble","DynamicRank","DynamicScale","DynamicChart","DynamicGram","DynamicPair","DynamicTree","DynamicHankel","DynamicRecurrence","DynamicEnd","DynamicPolicy"]
AUDITED = ["ScalarDecision.base_pos","ScalarDecision.base_distinct","ScalarDecision.interior_near","ScalarDecision.sample_deriv","ScalarDecision.tangent_eval","ScalarDecision.price_deriv","OrderWindow.positive_multiplicities","OrderWindow.double_zero","OrderWindow.sampled_derivative_eval","OrderWindow.double_unique","ScalarDecision.tangent_left","ScalarDecision.tangent_right","ScalarDecision.expand_dual","ScalarDecision.waves_full","ScalarDecision.prescribe","ScalarDecision.leave_one","ScalarDecision.avoid_countable","ScalarDecision.finite_exceptional","ScalarDecision.all_scales","ScalarDecision.generic_scale","ScalarDecision.chart_strict","ScalarDecision.chart_onto","ScalarDecision.chart_move_near","ScalarDecision.chart_move","ScalarDecision.hard_point","BoundaryGram.positive_realization_exact","BoundaryGram.positive_realization","ScalarDecision.distinct_near","ScalarDecision.realize_all","ScalarDecision.all_pairs","ScalarDecision.path_size","ScalarDecision.path_pos","ScalarDecision.path_reply","ScalarDecision.implement","ScalarDecision.initial_alt","ScalarDecision.make_rule","ScalarDecision.residual","ScalarDecision.hankel_exists","ScalarDecision.hankel_any","ScalarDecision.pad_eq","ScalarDecision.fit_pad","ScalarDecision.propagate","ScalarDecision.recurrence_exact","ScalarDecision.explicit_decoder","ScalarDecision.unavoidable","ScalarDecision.adaptive_minimum","ScalarDecision.at_refit_length","BoundaryGram.covers_tree","BoundaryGram.optimal_policy"]


def local_files():
    own, old = real.local_files()
    del own['RealJoint']
    for name in MODULES:
        assert name not in own
        own[name] = (HERE/(name+'.lean')).read_bytes()
    assert len(own)==99
    names = list(dict.fromkeys([*old, *AUDITED]))
    assert len(names) == 356
    headers = ['import '+name for name in own]
    src = '\n'.join(headers + [''] + ['#print axioms '+n for n in names])+'\n'
    own['DynamicJoint'] = src.encode('utf8')
    return own, names


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (HERE/'PATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 25
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = COMMAND([lean,*gram.FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo',type=Path,default=HERE.parents[2])
    ap.add_argument('--packages',type=Path,default=STUDY/'Lean/.lake/packages')
    ap.add_argument('--cache',type=Path,help='optional byte-pinned Gram upstream dependency cache')
    args = ap.parse_args()
    repo = args.repo.resolve(strict=True)
    shared.COMMAND = COMMAND
    src,extra = shared.check_tables(repo)
    own,audited = local_files()
    combined = {**extra, **own}
    assert not (src.keys() & combined.keys()) and len(combined)==106
    libs = gram.deps(repo,args.packages.resolve(strict=True))
    assert all(not (lib/(name+'.olean')).exists() for lib in libs for name in own)
    prefix = Path(subprocess.check_output(['lean','--print-prefix'],cwd=HERE,text=True).strip())
    ext = '.exe' if sys.platform == 'win32' else ''
    lean = prefix/'bin'/('lean'+ext)
    checker = prefix/'bin'/('leanchecker'+ext)
    ver = subprocess.check_output([lean,'--version'],cwd=HERE,text=True).strip()
    assert 'version 4.37.1,' in ver
    print(ver)
    print('mathlib',gram.MATH)
    with tempfile.TemporaryDirectory(prefix='dynamic_sampling_') as tmp:
        dest = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libs,prefix/'lib/lean'])),
                   LEAN_NUM_THREADS='1')
        shared.prepare(src,args.cache,dest,env,lean)
        print('Building',len(combined),'further modules from source',*gram.FLAGS,flush=True)
        for name,data in combined.items():
            assert not gram.by_pass.search(data),name
            print(name,sha256(data).hexdigest(),flush=True)
            rel = Path(*name.split('.'))
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            (dest/rel.with_suffix('.lean')).write_bytes(data)
            result = COMMAND([lean,*gram.FLAGS,'-o',rel.with_suffix('.olean'),
                              rel.with_suffix('.lean')],dest,env)
            if name == 'DynamicJoint':
                print(result.strip(),flush=True)
                shared.audit(result,audited)
        print('Clean build PASS (local files and six additional book modules)',flush=True)
        names = [*src,*combined]
        pre = gram.fingerprints(dest,names)
        inspect_paths(dest,env,lean)
        assert pre == gram.fingerprints(dest,names)
        print('leanchecker --fresh DynamicJoint',flush=True)
        out = COMMAND([checker,'--verbose','--fresh','DynamicJoint'],dest,env)
        assert 'replaying DynamicJoint with --fresh' in out
        print(out.strip(),flush=True)
        assert pre == gram.fingerprints(dest,names)
        print('Kernel replay PASS',flush=True)


if __name__=='__main__':
    verify()
