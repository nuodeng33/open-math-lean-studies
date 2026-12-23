"""Compare the MF-01 companion proof, its recorded evidence, and this monograph.

Requires the local Git objects for the three pins below. This offline check does
not execute code from a sibling branch and is not a substitute for Lean replay.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

BRIDGE = 'eccec03246546d55c8436fe3e242baeed9691443'
SIGN = '672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a'
CORE = '33b417a6821d34a284b3c8b116e5612eaff7d356'
LOG = '11ac91412a69f189b906809cc67e805d90f1328c325fb62efdb6a44aba9691ee'
LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
IMPORT = re.compile(r'^(?:public )?import (?:all )?([\w.]+)\s*$', re.M)
LIBS = ('SignCompetition', 'SignBudget', 'StructureCompetition')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(['git', *args])


def snapshot(ref, directory):
    with tarfile.open(fileobj=io.BytesIO(git('archive', '--format=tar', ref + ':' + directory))) as tar:
        return {m.name: tar.extractfile(m).read() for m in tar if m.isfile()}


def modules(files, name):
    return {key[:-5].replace('/', '.'): data for key, data in files.items()
            if key.endswith('.lean') and (key.startswith(name + '/') or key == name + '.lean')}


def fingerprint(files, name):
    h = hashlib.sha256()
    names = sorted(p for p in files if p.startswith(name + '/') and p.endswith('.lean'))
    for p in [name + '.lean', *names, 'Audit.lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
        h.update(p.encode() + b'\x00' + files[p].replace(b'\r\n', b'\n') + b'\x00')
    return h.hexdigest()


def check(ref):
    pinned = git('rev-parse', '--verify', '--end-of-options', ref + '^{tree}').strip().decode()
    require(git('rev-parse', BRIDGE + ':SignBudget') == git('rev-parse', SIGN + ':SignBudget'),
            'SignBudget differs from its pinned baseline')
    data = {k: snapshot(CORE if k == LIBS[2] else BRIDGE, k + '/Lean') for k in LIBS}
    local = snapshot(pinned, 'StructureCompetition/Lean')
    log = git('show', BRIDGE + ':SignCompetition/checks/replay.txt')
    require(hashlib.sha256(log).hexdigest() == LOG, 'unexpected companion log')
    output = log.decode()
    require(LEAN in output and output.rstrip().endswith('PASS sign_competition'), 'missing success marker')
    for name, label in zip(LIBS, ('Bridge', 'MF-01')):
        require(label + ' snapshot ' + fingerprint(data[name], name) in output, name + ' input mismatch')
    for files in [*data.values(), local]:
        require(files['lean-toolchain'].strip() == b'leanprover/lean4:v4.37.1', 'mismatched Lean')
        pkgs = {p['name']: p for p in json.loads(files['lake-manifest.json'])['packages']}
        require(pkgs['mathlib']['rev'] == MATHLIB, 'mismatched mathlib')
        if files is data[LIBS[0]]:
            require(pkgs['structure_competition']['rev'] == CORE, 'unexpected upstream')
    src = {key: raw for lib, files in data.items() for key, raw in modules(files, lib).items()}
    pending = [LIBS[0]]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen or name.split('.')[0] not in LIBS:
            continue
        seen.add(name)
        pending.extend(IMPORT.findall(src[name].decode()))
    for name, n in zip(LIBS, (31, 102, 69)):
        group = {m for m in seen if m.split('.')[0] == name}
        require(len(group) == n, (name, len(group)))
        if name == 'StructureCompetition':
            current = modules(local, name)
            for mod in group:
                require(src[mod] == current[mod], 'review changed dependency ' + mod)
        else:
            require(group == set(modules(data[name], name)), name + ' unreachable sources')
        require(f'Replayed {n} {name} modules' in output, 'incomplete recorded replay')
    queries = [q for name in ('SignBudget', 'SignCompetition')
               for q in re.findall(r'^#print axioms (\S+)$', data[name]['Audit.lean'].decode(), re.M)]
    results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    require(len(set(queries)) == len(queries) == 174 and queries == [q for q, _ in results],
            'audit targets differ from recorded output')
    for q, axs in results:
        require(set(axs.split(', ')) <= AXIOMS, q)
    links = re.findall(r'^PROOF (\S+) -> (\S+)$', output, re.M)
    require(len(links) == len(set(links)) == 32, 'proof dependency count')
    require(set(re.findall(r'^MODULE (\S+)$', output, re.M)) == set(modules(data[LIBS[0]], LIBS[0])),
            'unexpected recorded bridge modules')
    print('Source match. 69 shared modules, 31 bridge modules, 102 original modules.')
    print('Companion log verified. 174 axiom queries and 32 proof dependencies.')
    return {k: src[k] for k in sorted(seen)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ref', nargs='?', default='HEAD')
    check(parser.parse_args().ref)
