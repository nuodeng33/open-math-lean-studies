"""Run in StructureCompetition/Lean. Regenerate P2 audit imports with --generate."""
import argparse
import concurrent.futures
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


def run(cmd, **kw):
    result = subprocess.run(cmd, text=True, encoding='utf-8', stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, **kw)
    if result.returncode:
        raise RuntimeError(' '.join(cmd) + '\n' + result.stdout[-4500:])
    return result.stdout


def verify(path):
    src = path.read_text(encoding='utf-8')
    if FORBIDDEN.search(src):
        raise RuntimeError(f'{path}: restricted token')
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
    return {'source':path.as_posix(), 'axioms':{n: [] if not d else [s.strip() for s in d.split(',')] for n,d in actual}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    if args.generate:
        AUDIT.write_text(targets(), encoding='utf-8', newline='\n')
        sys.exit()
    if AUDIT.read_text(encoding='utf-8') != targets():
        raise RuntimeError('P2 audit list requires regeneration')
    if LEAN not in run(['lean', '--version']):
        raise RuntimeError('unexpected compiler')
    manifest = json.loads(Path('lake-manifest.json').read_text(encoding='utf-8'))
    packages = {p['name']: p['rev'] for p in manifest['packages']}
    if packages['mathlib'] != MATHLIB:
        raise RuntimeError('unexpected mathlib')
    build = run(['lake','build'])
    if re.search(r'^warning:', build, re.M):
        raise RuntimeError('\n'.join(l for l in build.splitlines() if l.startswith('warning:'))[:1500])
    print(build.splitlines()[-1], flush=True)
    for name, rev in packages.items():
        pkg = Path('.lake/packages') / name
        if run(['git','rev-parse','HEAD'], cwd=pkg).strip() != rev:
            raise RuntimeError(f'unexpected revision: {name}')
    paths = sorted([*Path('.').glob('*.lean'), *(p for d in ('StructureCompetition','Audit','MonographABC') for p in Path(d).rglob('*.lean'))])
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(verify, paths))
    count = sum(len(row['axioms']) for row in results)
    print(f'{len(paths)} modules, {count} axiom results. All checked with --trust=0.')
    if args.report:
        args.report.write_text(json.dumps(dict(lean=LEAN, pins=packages, checks=results),
                                          indent=2, ensure_ascii=False)+'\n', encoding='utf-8')
