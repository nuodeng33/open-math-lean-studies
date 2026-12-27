"""Negative tests against fresh copies in memory. No fixtures on disk."""
import argparse
import base64
import copy
import json
from pathlib import Path
import zlib

from evidence import load, packet, sha
from replay import ARCHIVE, HERE, build, literals, match, original, validate, verify


def reject(what, fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('accepted ' + what)


def receipt_tests(v):
    raw = (v/'SplitReceipts/Evidence/177.b64').read_bytes()
    b = json.loads(zlib.decompress(base64.b64decode(raw)))
    packet(raw, sha(raw.strip()), b['goals'])
    reject('wrong digest', packet, raw, '0'*64, b['goals'])
    reject('wrong claim', packet, raw, sha(raw.strip()), ['unrelated.claim'])
    kernel = next(k for k, t in b['logs'].items() if 'replaying NW177.Final' in t)
    audit = next(k for k, t in b['logs'].items() if k.startswith('Audit') and b['goals'][0] in t)
    for mutation in ('exit', 'trust', 'after', 'kernel', 'audit', 'hash', 'warning', 'strict', 'modules'):
        u = copy.deepcopy(b)
        if mutation == 'exit':
            u['exit'][kernel] = 1
        elif mutation == 'trust':
            u['identity']['flags'].remove('--trust=0')
        elif mutation == 'after':
            u['objects']['NW177.Final']['obj_after'] = '0'*64
        elif mutation == 'hash':
            u['hashes'][kernel] = '0'*64
        elif mutation == 'strict':
            for section in ('logs', 'exit', 'hashes'):
                u[section].pop('NW177.Final.strict.log')
        elif mutation in ('warning', 'modules'):
            u['logs'][audit] = (u['logs'][audit]+'warning: bad' if mutation == 'warning' else
                                u['logs'][audit].replace('AUDIT NW177.Final', 'AUDIT NW177.Prepare'))
            u['hashes'][audit] = sha(u['logs'][audit].encode())
        else:
            key = kernel if mutation == 'kernel' else audit
            u['logs'][key] = (u['logs'][key].replace('replaying NW177.Final', 'replaying NW177.Prepare')
                              if key == kernel else u['logs'][key].replace('propext', 'sorryAx'))
            u['hashes'][key] = sha(u['logs'][key].encode())
        changed = base64.b64encode(zlib.compress(json.dumps(u).encode()))
        reject(mutation, packet, changed, sha(changed), b['goals'])


def test(repo):
    v = repo/'MonographV2'
    receipt_tests(v)
    raw = (repo/ARCHIVE).read_bytes()
    reject('archive change', original, raw + b' ')
    a, rows = original(raw)
    for key, x in [('characteristic', 31), ('variables', rows[185]['variables'][::-1]),
                   ('id', 177), ('equations', 11), ('goal', '1'), ('row_sha256', rows[177]['row_sha256'])]:
        reject(key, match, rows[185], {**rows[185], key: x})
    f = load(v, 'Finite')
    text = (v/'Chapter03/Lean/SecondPoleLinkPeakDirectionRequirements.lean').read_text('utf8')
    reject('wrong original', literals, rows[273], a, f, text, 'orig276')
    data = build(repo)
    verify(data)
    rows = data['systems']
    for label, mutate in [
        ('missing', lambda r: r.pop(0)),
        ('duplicate', lambda r: r.insert(1, r[0])),
        ('coordinates', lambda r: r[193].update(goal='1')),
        ('family', lambda r: r[158]['proofs'].pop()),
        ('prerequisite', lambda r: r[279].update(uses=[272])),
        ('transfer', lambda r: r[4]['proofs'][0].pop('kernel')),
        ('actual field test', lambda r: r[273]['additional'][0].update(theorem='unrelated')),
        ('implication', lambda r: r[276]['additional'][1].pop('kernel')),
        ('provenance', lambda r: r[162]['history'].pop()),
        ('history', lambda r: r[178]['proofs'][0].update(kernel='k', audit='a')),
        ('endpoint', lambda r: r[278].update(proofs=r[277]['proofs']))]:
        changed = copy.deepcopy(rows)
        mutate(changed)
        reject(label, validate, changed)
    for label, mutate in [
        ('linked 177', lambda d: d['systems'][177].pop('additional')),
        ('status', lambda d: d['systems'][162].update(evidence='unverified')),
        ('boundary', lambda d: d['boundary'].pop('certificate')),
        ('source', lambda d: d['systems'][185]['proofs'][0].update(sha256='0'*64))]:
        changed = copy.deepcopy(data)
        mutate(changed)
        reject(label, verify, changed)
    print('FiniteRegister rejected 34 altered inputs or records.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=HERE.parents[1])
    test(p.parse_args().repo.resolve())
