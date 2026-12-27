"""Exercise source-map checks and, when supplied, a genuine build receipt."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import check_fixed as f


def reject(label, fn, *args):
    try:
        fn(*args)
    except (ValueError, RuntimeError, AssertionError):
        return
    raise RuntimeError('accepted '+label)


def test(repo, raw=None, digest=None):
    bundle = f.plan(repo)
    driver, _, manifest = bundle
    f.check_map((f.HERE/'SourceMap.json').read_bytes(),manifest)
    for label, mutate in [
        ('order', lambda a: a['order'].reverse()),
        ('principle', lambda a: a['sources'].pop(f.CORE)),
        ('link', lambda a: a['sources'].update(FixedA='0'*64)),
        ('wrong branch', lambda a: a['claims']['FixedA'].pop()),
        ('wrong flags', lambda a: a['toolchain']['flags'].remove('--trust=0')),
        ('missing original', lambda a: a['sources'].pop('ARealIndexLocal.ActualSaddles'))]:
        a = deepcopy(manifest)
        mutate(a)
        reject(label, f.check_map, (json.dumps(a, sort_keys=True, indent=2)+'\n').encode(), manifest)
    print('6 altered input maps rejected')
    if raw is None:
        return
    f.verify(bundle,raw,digest)
    reject('digest',f.verify,bundle,raw,'0'*64)
    original = driver.stock.unpack(raw)
    for label, change in [
        ('scope',lambda b: b.update(chapter=2)),
        ('roots',lambda b: b.update(roots=[])),
        ('identity',lambda b:b['identity']['flags'].remove('--trust=0')),
        ('source',lambda b:b['sources'].update(FixedA='0'*64)),
        ('object',lambda b:b['products'][f.NAME].pop('.olean')),
        ('exit',lambda b:b['strict'][f.NAME].update(exit=1)),
        ('statement',lambda b:b['strict'][f.NAME].update(text='')),
        ('axiom',lambda b:b['strict'][f.CORE].update(text=b['strict'][f.CORE]['text'].replace('propext','outside'))),
        ('audit probe',lambda b:b['audits'][0].update(input='0'*64)),
        ('missing audit',lambda b:b['audits'][0]['run'].update(text='')),
        ('batch',lambda b:b['kernel'].pop()),
        ('wrong replay',lambda b:b['kernel'][0].update(text='replaying FixedA\n')),
        ('empty replay',lambda b:b['kernel'][0].update(text=''))]:
        b = deepcopy(original)
        change(b)
        data = driver.stock.encode(b)
        reject(label,f.verify,bundle,data,f.sha(data))
    print('14 altered receipts rejected')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,default=f.HERE.parents[1])
    p.add_argument('--verify',type=Path)
    p.add_argument('--sha')
    a = p.parse_args()
    test(a.repo.resolve(),a.verify.read_bytes() if a.verify else None,a.sha)
