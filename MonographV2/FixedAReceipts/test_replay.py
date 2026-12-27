"""Check rejection of altered source maps, receipts and shared evidence."""
import argparse
from copy import deepcopy
from pathlib import Path
import sys
import importlib.util

spec = importlib.util.spec_from_file_location('check_fixed_receipts', Path(__file__).with_name('replay.py'))
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def run(repo):
    index, bundle, parent, now, log = r.load(repo)
    r.compare(index, bundle, parent, now, log)
    sys.path.insert(0, str(repo/'MonographV2/FixedA'))
    import test_fixed
    test_fixed.test(repo, (r.HERE/'Receipt.b64').read_bytes(), index['files']['Receipt.b64'])
    name = 'ARealIndexLocal.ActualSaddles'
    for label, change in [
        ('revision', lambda p,n,l:l.update(revision='0'*40)),
        ('failed', lambda p,n,l:l.update(failed=[name])),
        ('blocked', lambda p,n,l:l.update(blocked=['FixedA'])),
        ('fresh build', lambda p,n,l:l['changed'].remove(name)),
        ('root', lambda p,n,l:l.update(roots=['FixedAPrinciple'])),
        ('dependency record', lambda p,n,l:l['results'].update(FixedA='0'*64)),
        ('checker', lambda p,n,l:p[0].update(checker='0'*64)),
        ('source', lambda p,n,l:p[0]['sources'].update({name:'0'*64})),
        ('object', lambda p,n,l:p[0]['products'][name].update({'.olean':'0'*64})),
        ('log', lambda p,n,l:p[0]['strict'][name].update(text='altered')),
        ('parent graph', lambda p,n,l:p[1]['results'].update({name:'0'*64})),
        ('audit', lambda p,n,l:p[0]['audits'][0]['run'].update(text=
            p[0]['audits'][0]['run']['text'].replace('AUDIT ', 'ALTERED ',1))),
        ('new sources', lambda p,n,l:n['sources'].pop('FixedA'))]:
        p,n,l = deepcopy((parent,now,log))
        change(p,n,l)
        try:
            r.compare(index, bundle, p, n, l)
        except ValueError:
            continue
        raise RuntimeError('accepted '+label)
    print('13 altered completion or overlap records rejected.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=r.HERE.parents[1])
    run(parser.parse_args().repo.resolve())
