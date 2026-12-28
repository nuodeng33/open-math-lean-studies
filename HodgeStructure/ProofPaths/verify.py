"""Proof-term dependency check plus a single kernel replay of the shared applications.

Run from a checkout containing HodgeStructure. This tool reuses Gram/verify.py's
source, toolchain and cache checks. It never checks out or merges either branch.
Use Python 3.10+ with assertions enabled.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Re-run without -O.')
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
STUDY = HERE.parent / '穿越与霍奇类'


def spec(package):
    info = importlib.util.spec_from_file_location(package, STUDY / package / 'verify.py')
    mod = importlib.util.module_from_spec(info)
    info.loader.exec_module(mod)
    return mod


gram, turn, word, trace = map(spec, ['Gram', 'Turn', 'Window', 'Trace'])
COMMAND = gram.run


def check_tables(repo):
    upstream = gram.graph(repo, ['LogRank.TagMinimum', 'LogRank.LiftSchedule'])
    smaller = word.graph(repo, ['LogRank.LiftSchedule'])
    pinned = {name[:-5].replace('/', '.'): data for name, data in turn.pinned(repo)}
    assert len(upstream) == 1080 and gram.tree_digest(upstream) == gram.SOURCE_HASH
    assert len(smaller) == 1057 and word.tree_digest(smaller) == word.SOURCE_HASH
    assert all(upstream[name] == v for name, v in smaller.items())
    assert list(pinned) == turn.BOOK
    for name, data in pinned.items():
        rel = name.replace('.', '/') + '.lean'
        other = subprocess.check_output(['git', '-C', str(repo), 'show', gram.REV + ':' + turn.PREFIX + rel])
        assert data == other and upstream.get(name, data) == data, name
    print('Book', turn.REV, '9 source files match', gram.REV)
    print('Word', word.REV, '1057 source files byte-identical in the 1080-module import')
    print('Upstream', gram.REV, gram.SOURCE_HASH)
    extra = {n:v for n,v in pinned.items() if n not in upstream}
    assert len(extra) == 6
    return upstream, extra


def local_files():
    owners = {name: gram.PARENTS.get(name, 'Gram') for name in gram.MODULES[:-1]}
    owners['WindowWord'] = 'Window'
    for module in turn.MODULES:
        if module in turn.BOOK or module == 'TurnAudit':
            continue
        source = 'Support' if module.startswith('Support') else (
            'Window' if module == 'WindowCore' else 'Turn')
        assert owners.setdefault(module, source) == source
    assert len(owners) == 51
    assert [p.relative_to(STUDY).as_posix() for p in STUDY.rglob('WindowCore.lean')
            if '.lake' not in p.parts] == ['Window/WindowCore.lean']
    audited = list(dict.fromkeys([*gram.AUDITED, *turn.AUDITED, *trace.AUDITED,
        'OrderWindow.Word.length_tail', 'OrderWindow.Word.value', 'OrderWindow.Word.finite_modes',
        'OrderWindow.Word.recover_ray', 'OrderWindow.Word.recover_F']))
    sources = {n:(STUDY/owner/(n+'.lean')).read_bytes() for n,owner in owners.items()}
    headers = ['import '+name for name in sources]
    src = '\n'.join(headers + [''] + ['#print axioms '+n for n in audited])+'\n'
    sources['SharedAudit'] = src.encode('utf8')
    return sources, audited


def prepare(src, cache, dest, env, lean):
    if cache is not None:
        stored = gram.fingerprints(cache, src)
        assert gram.table_digest(stored) == gram.CACHE_HASH
        for rel in stored:
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(cache/rel,dest/rel)
        assert gram.fingerprints(dest,src) == stored
        print('Reused only pinned upstream objects', gram.CACHE_HASH, flush=True)
    else:
        for i,(name,data) in enumerate(src.items(),1):
            rel = Path(*name.split('.'))
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            (dest/rel.with_suffix('.lean')).write_bytes(data)
            COMMAND([lean,*gram.FLAGS,'-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                     '-o',rel.with_suffix('.olean'),rel.with_suffix('.lean')],dest,env)
            if i%50 == 0 or i == len(src):
                print('Compiled', i, 'upstream modules', flush=True)


def audit(result, requested):
    seen = set()
    for name,raw in re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",result,re.M):
        assert name not in seen, name
        assert {x.strip() for x in raw.split(',') if x.strip()} <= gram.ALLOWED, (name,raw)
        seen.add(name)
    assert seen == set(requested), seen ^ set(requested)
    print('Axiom audit PASS:', len(seen), 'distinct declarations',flush=True)


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (HERE/'Inspect.lean').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 19
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = COMMAND([lean,*gram.FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo',type=Path,default=HERE.parents[1])
    ap.add_argument('--packages',type=Path,default=STUDY/'Lean/.lake/packages')
    ap.add_argument('--cache',type=Path,help='optional byte-pinned Gram upstream dependency cache')
    args = ap.parse_args()
    repo = args.repo.resolve(strict=True)
    src,extra = check_tables(repo)
    own,audited = local_files()
    combined = {**extra, **own}
    assert not (src.keys() & combined.keys()) and len(combined)==58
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
    with tempfile.TemporaryDirectory(prefix='shared_core_') as tmp:
        dest = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libs,prefix/'lib/lean'])),
                   LEAN_NUM_THREADS='1')
        prepare(src,args.cache,dest,env,lean)
        print('Building',len(combined),'further modules from source',*gram.FLAGS,flush=True)
        for name,data in combined.items():
            assert not gram.by_pass.search(data),name
            print(name,sha256(data).hexdigest(),flush=True)
            rel = Path(*name.split('.'))
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            (dest/rel.with_suffix('.lean')).write_bytes(data)
            result = COMMAND([lean,*gram.FLAGS,'-o',rel.with_suffix('.olean'),
                              rel.with_suffix('.lean')],dest,env)
            if name == 'SharedAudit':
                print(result.strip(),flush=True)
                audit(result,audited)
        print('Clean build PASS (local files and six additional book modules)',flush=True)
        names = [*src,*combined]
        pre = gram.fingerprints(dest,names)
        inspect_paths(dest,env,lean)
        assert pre == gram.fingerprints(dest,names)
        print('leanchecker --fresh SharedAudit',flush=True)
        out = COMMAND([checker,'--verbose','--fresh','SharedAudit'],dest,env)
        assert 'replaying SharedAudit with --fresh' in out
        print(out.strip(),flush=True)
        assert pre == gram.fingerprints(dest,names)
        print('Kernel replay PASS',flush=True)


if __name__=='__main__':
    verify()
