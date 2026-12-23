"""Run in StructureCompetition/Lean. Regenerate the programmatic audit imports with --generate."""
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
CUBIC_AUDIT = Path('Audit/AxiomsCubic.lean')
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:@\[.*?\]\s*)?(?:protected )?(?:theorem|lemma)\s+([^\s(:{]+)", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe|extern|debug\.skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler)\b|decide\s+\+native")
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
                             if path.name.startswith(('Block', 'Coefficient', 'Critical', 'Global', 'Maximal',
                                                      'Differential', 'LeadingSign', 'SharpRanges')))
    lines.extend(['', '-- Parameterized degree construction',
                  '#print axioms StructureCompetition.MatrixPolynomial.sharpPoly_natDegree',
                  '#print axioms StructureCompetition.MatrixPolynomial.sharpPoly_small'])
    lines.extend(collect_targets(P3, extension_files))
    return '\n'.join(lines) + '\n'


def cubic_targets():
    lines = namespaced_targets('CubicMenus').splitlines()
    for path in sorted(P3.glob('Cube*.lean')):
        lines += ['', '-- ' + path.name]
        ns = 'StructureCompetition.CubicMenus.'
        lines.extend('#print axioms ' + ns + d for d in DECL.findall(path.read_text(encoding='utf-8')))
    return '\n'.join(lines) + '\n'


def namespaced_targets(root):
    """Nested namespaces with named ends, one per line in the new chapters."""
    directory = Path('StructureCompetition', root)
    lines = ['module', '', f'public import StructureCompetition.{root}', '',
             '-- Every public lemma and theorem in this chapter.']
    lines.extend(collect_targets(directory, sorted(directory.rglob('*.lean'), key=Path.as_posix)))
    return '\n'.join(lines) + '\n'


def collect_targets(directory, paths):
    lines = []
    for path in paths:
        lines += ['', '-- ' + path.relative_to(directory).as_posix()]
        scopes = []
        for line in path.read_text(encoding='utf-8').splitlines():
            opened = re.fullmatch(r'namespace\s+(\S+)', line)
            closed = re.fullmatch(r'end\s+(\S+)', line)
            if opened:
                scopes.append(opened.group(1))
            elif closed and scopes and closed.group(1) == scopes[-1]:
                scopes.pop()
            elif match := DECL.match(line):
                name = '.'.join(scopes + [match.group(1)])
                lines.append('#print axioms ' + name)
        if scopes:
            raise RuntimeError(f'unclosed namespace in {path}: {scopes}')
    return lines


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


def inspect_environment(paths):
    """Inspect every local declaration, including private and generated helpers."""
    modules = {'.'.join(p.with_suffix('').parts) for p in paths}
    scan = 'import Lean\n' + ''.join(f'import {m}\n' for m in sorted(modules)) + """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if (`StructureCompetition).isPrefixOf modName || (`Audit).isPrefixOf modName ||
        (`MonographABC).isPrefixOf modName then
      let mut total : Nat := 0
      let mut proofs : Nat := 0
      let mut used : NameSet := {}
      for name in md.constNames do
        let some ci := env.find? name | throwError "missing declaration {name}"
        total := total + 1
        if ci.isTheorem then proofs := proofs + 1
        for ax in ← collectAxioms name do
          unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {name}"
          used := used.insert ax
      logInfo m!"AUDIT_MODULE {modName} {total} {proofs} {used.toArray}"
"""
    out = run(['lake', 'env', 'lean', '--trust=0', '--stdin'], input=scan)
    records = re.findall(r'^AUDIT_MODULE (\S+) (\d+) (\d+) #?\[([^\]]*)\]$', out, re.M)
    by_module = {name: dict(constants=int(n), theorem_constants=int(th),
                            axioms=sorted(x.strip() for x in deps.split(',') if x.strip()))
                 for name, n, th, deps in records}
    if set(by_module) != modules or len(records) != len(modules):
        raise RuntimeError(f'environment scan mismatch {set(by_module) ^ modules}\n{out[-700:]}')
    for name, row in by_module.items():
        if not set(row['axioms']) <= ALLOWED:
            raise RuntimeError(f'{name}: unexpected axiom scan {row}')
    total = sum(row['constants'] for row in by_module.values())
    print(f'{total} local declarations scanned across {len(modules)} modules.', flush=True)
    return dict(sorted(by_module.items()))


def replay_modules(modules, lock, batch):
    """Use the compiler's LeanChecker.replayFromImports on exact module names.

    The stock CLI accepts a prefix and creates all replay tasks together.
    Small isolated processes avoid retaining an entire chapter at once.
    Zero selects the original whole-library CLI.
    """
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    prefix = ['flock', str(lock)] if lock else []
    if batch < 0:
        raise ValueError("negative replay batch size")
    if not batch:
        targets = sorted({m.split('.')[0] for m in modules})
        out = run(prefix + ['lake', 'env', 'leanchecker', '-v', *targets], env=env)
        return sorted(re.findall(r'^replaying (\S+)$', out, re.M))

    names = sorted(modules)
    for name in names:
        if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*', name):
            raise RuntimeError(f"unexpected module name {name!r}")
    replayed = []
    for start in range(0, len(names), batch):
        targets = names[start:start+batch]
        requested = ', '.join(json.dumps(n) for n in targets)
        # This is an external audit of previously built files. No proof is
        # imported from the generated input. Report only successful calls.
        program = f"""import LeanChecker
open Lean
#eval do
  initSearchPath (← findSysroot)
  for name in [{requested}] do
    replayFromImports name.toName
    IO.println s!"replaying {{name}}"
"""
        out = run(prefix + ['lake', 'env', 'lean', '--trust=0',
                            '-DwarningAsError=true', '--stdin'], input=program, env=env)
        got = re.findall(r'^replaying (\S+)$', out, re.M)
        if got != targets:
            raise RuntimeError(f"replay mismatch: {targets!r}\n{out[-1200:]}")
        replayed += got
        print(f'Replayed {len(replayed)}/{len(names)} through {targets[-1]}.', flush=True)
    return replayed


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--replay', action='store_true', help='replay local modules from their imports')
    parser.add_argument('--replay-lock', type=Path,
                        help='optional flock path shared with concurrent verification runs')
    parser.add_argument('--replay-batch', type=int, default=12,
                        help='modules per isolated LeanChecker invocation, 0 for the stock CLI')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    generated = {AUDIT: targets(), P3_AUDIT: extension_targets(), CUBIC_AUDIT: cubic_targets(),
                 Path('Audit/AxiomsSpacing.lean'): namespaced_targets('Spacing'),
                 Path('Audit/AxiomsCubicArithmetic.lean'): namespaced_targets('CubicArithmetic'),
                 Path('Audit/AxiomsCubicTransition.lean'): namespaced_targets('CubicTransition'),
                 Path('Audit/AxiomsSharedReadout.lean'): namespaced_targets('SharedReadout'),
                 Path('Audit/AxiomsBinaryMode.lean'): namespaced_targets('BinaryMode'),
                 Path('Audit/AxiomsPencilSelection.lean'): namespaced_targets('PencilSelection'),
                 Path('Audit/AxiomsThreeShared.lean'): namespaced_targets('ThreeShared'),
                 Path('Audit/AxiomsMomentComparison.lean'): namespaced_targets('MomentComparison'),
                 Path('Audit/AxiomsBinaryForms.lean'): namespaced_targets('BinaryForms'),
                 Path('Audit/AxiomsRealProjection.lean'): namespaced_targets('RealProjection'),
                 Path('Audit/AxiomsSemiGeometry.lean'): namespaced_targets('SemiGeometry'),
                 Path('Audit/AxiomsTranslatedMatrices.lean'): namespaced_targets('TranslatedMatrices'),
                 Path('Audit/AxiomsIsolatedGaps.lean'): namespaced_targets('IsolatedGaps'),
                 Path('Audit/AxiomsAngular.lean'): namespaced_targets('Angular'),
                 Path('Audit/AxiomsIntrinsic.lean'): namespaced_targets('Intrinsic'),
                 Path('Audit/AxiomsProjectionBands.lean'): namespaced_targets('ProjectionBands'),
                 Path('Audit/AxiomsProjectionAxis.lean'): namespaced_targets('ProjectionAxis'),
                 Path('Audit/AxiomsTriangulation.lean'): namespaced_targets('Triangulation'),
                 Path('Audit/AxiomsIntrinsicExamples.lean'): namespaced_targets('IntrinsicExamples')}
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
                                                     'lake-manifest.json', 'verify.py', 'check_cubic_lean.py', 'Audit/transition_referee.py')]}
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
    environment = inspect_environment(paths)
    replay = []
    if args.replay:
        modules = {'.'.join(p.with_suffix('').parts) for p in paths}
        replay = replay_modules(modules, args.replay_lock, args.replay_batch)
        if sorted(modules) != replay:
            raise RuntimeError(f'replay coverage mismatch: {modules ^ set(replay)}')
        print(f'{len(replay)} local modules replayed from imports.', flush=True)
    if hashes() != initial:
        raise RuntimeError('source changed during verification')
    if args.report:
        args.report.write_text(json.dumps(dict(lean=LEAN, pins=packages, sha256=initial,
                                                replay_from_imports=replay, checks=results,
                                                environment=environment),
                                          indent=2, ensure_ascii=False)+'\n', encoding='utf-8')
