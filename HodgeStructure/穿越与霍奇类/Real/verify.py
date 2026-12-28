"""One environment for the real sampling results, Gram, Cycle and the book.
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
cycle = shared.spec('Cycle')
COMMAND = gram.run
MODULES = ["RealSigns","RealSamples","RealInterp","RealRecover","RealPick","RealWord","RealBlind","RealGram","RealDecoder","RealAtomPoly","RealAtoms","RealScale","RealTests","RealOptimal","RealCapacity","RealFamilies","RealParity","RealCompare"]
AUDITED = ["OrderWindow.sign_bound","OrderWindow.count_positive","OrderWindow.count_signed","OrderWindow.count_support","OrderWindow.positive_separates","OrderWindow.sampled_coeff","OrderWindow.sampled_eval","OrderWindow.sampled_sub","OrderWindow.alternating_separates","OrderWindow.interpolate_set","OrderWindow.sample_recover","OrderWindow.positive_recover","OrderWindow.alternating_recover","OrderWindow.disj_recover","OrderWindow.sample_visible_re","OrderWindow.sample_visible","OrderWindow.pick_alternating","OrderWindow.pick_loose","OrderWindow.Word.recover_sampled","OrderWindow.Word.recover_F_sampled","OrderWindow.alternating_cut","OrderWindow.Signal.expand","OrderWindow.identify","OrderWindow.agree","OrderWindow.predict_exact","BoundaryGram.rule_exact","BoundaryGram.samples_exact","BoundaryGram.covers_samples","BoundaryGram.blind_exact","BoundaryGram.blind_price_eq","BoundaryGram.covers_blind","OrderWindow.atom_coeff","OrderWindow.atom_positive","OrderWindow.atom_degree","OrderWindow.atom_off","OrderWindow.atom_eval","OrderWindow.atom_test","BoundaryGram.diagonal_pair_exact","BoundaryGram.diagonal_pair","BoundaryGram.scale_moment","BoundaryGram.scale_card","BoundaryGram.scaled_score","BoundaryGram.prescribed_pair","BoundaryGram.hide","BoundaryGram.decode_large","BoundaryGram.decode_direct","BoundaryGram.initial_good","BoundaryGram.default_plan","BoundaryGram.decode_initial","BoundaryGram.score_pair","BoundaryGram.decode_small_iff","BoundaryGram.decode_iff","BoundaryGram.decode_minimum","SpectralMenu.Renewal.sparse_capacity","SpectralMenu.Renewal.finite_upper","SpectralMenu.Renewal.real_cover","SpectralMenu.Renewal.PositiveModes.real","SpectralMenu.Renewal.no_charge","SpectralMenu.Renewal.family_score","SpectralMenu.Renewal.positive_cover","SpectralMenu.Renewal.positive_score","SpectralMenu.Renewal.two_parities","SpectralMenu.Renewal.parity_cover","SpectralMenu.Renewal.signed_cover","SpectralMenu.Renewal.signed_score","SpectralMenu.Renewal.comparison"]


def local_files():
    own, old = shared.local_files()
    del own['SharedAudit']
    for name in cycle.MODULES:
        if name in cycle.BOOK or name == 'CycleAudit':
            continue
        if name in cycle.PARENTS:
            assert name in own
            continue
        assert name not in own
        own[name] = (STUDY/'Cycle'/(name+'.lean')).read_bytes()
    for name in MODULES:
        assert name not in own
        own[name] = (HERE/(name+'.lean')).read_bytes()
    assert len(own)==87
    names = list(dict.fromkeys([*old, *cycle.AUDITED, *AUDITED]))
    assert len(names) == 307
    headers = ['import '+name for name in own]
    src = '\n'.join(headers + [''] + ['#print axioms '+n for n in names])+'\n'
    own['RealJoint'] = src.encode('utf8')
    return own, names


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (HERE/'PATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 21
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
    assert not (src.keys() & combined.keys()) and len(combined)==94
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
    with tempfile.TemporaryDirectory(prefix='real_sampling_') as tmp:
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
            if name == 'RealJoint':
                print(result.strip(),flush=True)
                shared.audit(result,audited)
        print('Clean build PASS (local files and six additional book modules)',flush=True)
        names = [*src,*combined]
        pre = gram.fingerprints(dest,names)
        inspect_paths(dest,env,lean)
        assert pre == gram.fingerprints(dest,names)
        print('leanchecker --fresh RealJoint',flush=True)
        out = COMMAND([checker,'--verbose','--fresh','RealJoint'],dest,env)
        assert 'replaying RealJoint with --fresh' in out
        print(out.strip(),flush=True)
        assert pre == gram.fingerprints(dest,names)
        print('Kernel replay PASS',flush=True)


if __name__=='__main__':
    verify()
