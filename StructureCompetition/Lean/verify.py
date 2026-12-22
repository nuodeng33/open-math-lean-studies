"""Run in StructureCompetition/Lean. Regenerate P2 and P3 extension audit imports with --generate."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
P2 = Path("StructureCompetition/Symmetric")
AUDIT = Path("Audit/AxiomsSymmetric.lean")
P3 = Path("StructureCompetition/MatrixPolynomial")
P3_AUDIT = Path("Audit/AxiomsExtensions.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:@\[.*?\]\s*)?(?:protected )?(?:theorem|lemma)\s+([^\s(:{]+)", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe|extern)\b")
PRINT = re.compile(r"^#print axioms\s+(\S+)", re.M)
RESULT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)
LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'


def targets():
    lines = ['module', '', 'public import StructureCompetition.Symmetric', '',
             '-- Public P2 lemmas and theorems, including the three inherited modules.']
    for path in sorted(P2.glob("*.lean")):
        lines += ['', '-- ' + path.name]
        ns = 'StructureCompetition.'
        if path.stem == 'Spectral':
            ns += 'HermMat.'
        elif path.stem != 'SchattenNorm':
            ns += 'RankOneAtom.'
        lines.extend('#print axioms ' + ns + d for d in DECL.findall(path.read_text(encoding='utf-8')))
    return '\n'.join(lines) + '\n'


def extension_targets():
    lines = ['module', '', 'public import StructureCompetition.MatrixPolynomial', '',
             '-- P3 extensions to the inherited matrix polynomial chapter.']
    extension_files = sorted(path for path in P3.glob('*.lean')
                             if path.name.startswith(('Block', 'Coefficient', 'Maximal')))
    lines.extend(['', '-- Parameterized degree construction',
                  '#print axioms StructureCompetition.MatrixPolynomial.sharpPoly_small'])
    for path in extension_files:
        lines += ['', '-- ' + path.name]
        ns = 'StructureCompetition.MatrixPolynomial.'
        lines.extend('#print axioms ' + ns + d for d in DECL.findall(path.read_text(encoding='utf-8')))
    return '\n'.join(lines) + '\n'


def run(cmd, **kw):
    result = subprocess.run(cmd, text=True, encoding='utf-8', stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, **kw)
    if result.returncode:
        raise RuntimeError(' '.join(cmd) + '\n' + result.stdout[-4500:])
    return result.stdout


def verify(path):
    src = path.read_text(encoding='utf-8')
    out = run(['lake', 'env', 'lean', '--trust=0', '-DautoImplicit=false',
               '-DrelaxedAutoImplicit=false', str(path)])
    if re.search(r'\b(?:warning|error)(?:\([^)]*\))?:', out):
        raise RuntimeError(f'{path}: diagnostic\n{out[:1300]}')
    expected = PRINT.findall(src)
    actual = RESULT.findall(out)
    if len(expected) != len(actual):
        raise RuntimeError(f'{path}: output count {len(actual)} expected {len(expected)}\n{out[:800]}')
    for target, (name, deps) in zip(expected, actual):
        if name != target and not name.endswith('.' + target):
            raise RuntimeError(f'{path}: expected {target}, got {name}')
        if deps and not {s.strip() for s in deps.split(',')} <= ALLOWED:
            raise RuntimeError(f'{name}: {deps}')
    if len({name for name, _ in actual}) != len(actual):
        raise RuntimeError(f'{path}: duplicate axiom check')
    return {'source':path.as_posix(), 'axioms':{n: [] if not d else [s.strip() for s in d.split(',')] for n,d in actual}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--replay', action='store_true', help='replay local modules from their imports')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    generated = {AUDIT: targets(), P3_AUDIT: extension_targets()}
    for file, data in generated.items():
        if args.generate:
            file.write_text(data, encoding='utf-8', newline='\n')
        elif file.read_text(encoding='utf-8') != data:
            raise RuntimeError(f'{file}: list requires regeneration')
    if args.generate:
        sys.exit()
    if LEAN not in run(['lean', '--version']):
        raise RuntimeError('unexpected compiler')
    manifest = json.loads(Path('lake-manifest.json').read_text(encoding='utf-8'))
    packages = {p['name']: p['rev'] for p in manifest['packages']}
    if packages['mathlib'] != MATHLIB:
        raise RuntimeError('unexpected mathlib')
    paths = sorted([*Path('.').glob('*.lean'),
                    *(p for d in ('StructureCompetition', 'Audit', 'MonographABC')
                      for p in Path(d).rglob('*.lean'))])
    def hashes():
        return {p.as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in paths + [Path(f) for f in ('lakefile.toml', 'lean-toolchain',
                                                     'lake-manifest.json', 'verify.py')]}
    initial = hashes()
    for path in paths:
        for i, line in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
            if FORBIDDEN.search(line):
                raise RuntimeError(f'{path}:{i}: restricted token')
    build = run(['lake','build'])
    if re.search(r'^warning:', build, re.M):
        raise RuntimeError('\n'.join(l for l in build.splitlines() if l.startswith('warning:'))[:1500])
    print(build.splitlines()[-1], flush=True)
    for name, rev in packages.items():
        pkg = Path('.lake/packages') / name
        if run(['git','rev-parse','HEAD'], cwd=pkg).strip() != rev:
            raise RuntimeError(f'unexpected revision: {name}')
        if run(['git','status','--porcelain','--untracked-files=no'], cwd=pkg).strip():
            raise RuntimeError(f'dirty dependency: {name}')
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(verify, paths))
    count = sum(len(row['axioms']) for row in results)
    print(f'{len(paths)} modules, {count} axiom results. All checked with --trust=0.')
    replay = []
    if args.replay:
        modules = {'.'.join(p.with_suffix('').parts) for p in paths}
        out = run(['lake', 'env', 'leanchecker', '-v', *sorted({p.split('.')[0] for p in modules})],
                  env=dict(os.environ, LEAN_NUM_THREADS='2'))
        replay = sorted(re.findall(r'^replaying (\S+)$', out, re.M))
        if sorted(modules) != replay:
            raise RuntimeError(f'replay coverage mismatch: {modules ^ set(replay)}')
        print(f'{len(replay)} local modules replayed from imports.', flush=True)
    if hashes() != initial:
        raise RuntimeError('source changed during verification')
    if args.report:
        args.report.write_text(json.dumps(dict(lean=LEAN, pins=packages, sha256=initial,
                                                replay_from_imports=replay, checks=results),
                                          indent=2, ensure_ascii=False)+'\n', encoding='utf-8')
