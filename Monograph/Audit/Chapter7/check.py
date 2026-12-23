"""Read the Chapter 7 proofs and replay manifest from the same Git tree.

This check reads existing evidence only. To rebuild and replay, use the Lean
project's verify.py with --replay in a fresh checkout of the same revision.
"""
import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile


REPO = Path(__file__).resolve().parents[3]
PACKAGES = ('Intrinsic', 'IntrinsicExamples', 'ProjectionAxis', 'ProjectionBands',
            'Triangulation', 'RealProjection', 'SemiGeometry', 'StableCore')
ALLOW = {'propext', 'Quot.sound', 'Classical.choice'}
IMPORT = re.compile(r'^(?:public )?import (?:all )?((?:StructureCompetition|Audit)(?:\.\w+)*)\s*$', re.M)
PRINT = re.compile(r'^#print axioms\s+(\S+)', re.M)


def need(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO)


def check(ref):
    tree = git('rev-parse', '--verify', '--end-of-options', ref + '^{tree}').strip().decode()
    with tarfile.open(fileobj=io.BytesIO(git('archive', '--format=tar',
                                              tree + ':StructureCompetition/Lean'))) as archive:
        src = {m.name: archive.extractfile(m).read() for m in archive
               if m.isfile() and m.name.endswith('.lean')}
    report = json.loads(git('show', tree + ':Monograph/lean-audit.json'))
    stages = json.loads(git('show', tree + ':Monograph/Audit/Chapter7/verification.json'))
    complete = set(report['replay_from_imports'])
    checks = {row['source']: row['axioms'] for row in report['checks']}
    modules = set()
    todo = ['Audit.Axioms' + s for s in PACKAGES]
    while todo:
        mod = todo.pop()
        if mod in modules:
            continue
        modules.add(mod)
        file = mod.replace('.', '/') + '.lean'
        text = src[file].decode('utf-8')
        todo.extend(IMPORT.findall(text))
        need(mod in complete and stages['modes'][mod].endswith(':native'), 'replay ' + mod)
        need(hashlib.sha256(src[file]).hexdigest() == report['sha256'][file], 'source ' + mod)
        need(set(report['environment'][mod]['axioms']) <= ALLOW, 'environment ' + mod)
        need(len(PRINT.findall(text)) == len(checks[file]), 'print count ' + mod)
        for declaration, axioms in checks[file].items():
            need(set(axioms) <= ALLOW, 'axioms ' + declaration)
        for declaration in PRINT.findall(text):
            need(any(q == declaration or q.endswith('.' + declaration) for q in checks[file]),
                 'missing ' + declaration)
    for part in PACKAGES:
        prefix = 'StructureCompetition/' + part + '/'
        group = {k[:-5].replace('/', '.') for k in src if k.startswith(prefix)}
        need(group and group <= modules, 'unreachable in ' + part)
        print(f'{part}  {len(group)} sources, {len(checks["Audit/Axioms"+part+".lean"])} public checks')
    desc = Counter(stages['modes'][m] for m in modules)
    names = [m.replace('.', '/') + '.lean' for m in sorted(modules)]
    lines = ''.join(report['sha256'][f] + '  ' + f + '\n' for f in names)
    print(len(modules), 'modules,', sum(len(checks[n]) for n in names), 'public checks,',
          sum(report['environment'][m]['constants'] for m in modules), 'declarations')
    print('Recorded modes', dict(sorted(desc.items())))
    signature = hashlib.sha256(lines.encode()).hexdigest()
    print('Ordered source list SHA-256', signature)
    fresh = json.loads(git('show', tree + ':Monograph/Audit/Chapter7/independent.json'))
    need(fresh['source_list'] == signature, 'different blind-review snapshot')
    need(report['lean'] == fresh['lean'] and report['pins'] == fresh['pins'], 'blind-review pins')
    need(set(fresh['sha256']) == set(names), 'independent sources')
    need(set(fresh['built']) == modules == set(fresh['environment']), 'independent build')
    need(fresh['replay'] == fresh['built'], 'independent replay')
    for n in names:
        need(fresh['sha256'][n] == report['sha256'][n], n)
        mod = n[:-5].replace('/', '.')
        need(fresh['environment'][mod] == report['environment'][mod], mod)
        for name, ax in checks[n].items():
            need(fresh['axioms'].get(name) == sorted(ax), name)
    for name, ax in fresh['axioms'].items():
        need(set(ax) <= ALLOW, name)
    print('Independent results agree.', len(fresh['axioms']), 'named declarations checked.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('revision', nargs='?', default='HEAD')
    check(parser.parse_args().revision)
