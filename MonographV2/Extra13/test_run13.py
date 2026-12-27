"""Input tests run on all hosts. Receipt tests run once a real build is available."""
import argparse
from copy import deepcopy
from pathlib import Path
from run13 import HERE, prepare, digest, check_record, check_map, serialized


def reject(label, fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('accepted ' + label)


def test(inputs, raw=None, sha=None):
    _, args, plan = inputs
    check_map((HERE/'SourceMap.json').read_bytes(), plan)
    for label, mutate in [
        ('source', lambda p: p['sources'][p['order'][-1]].update(sha256='0'*64)),
        ('order', lambda p: p['order'].reverse()),
        ('missing module', lambda p: p['sources'].pop('BReflection.TransferExtra.Sys155')),
        ('dependency', lambda p: p['sources']['BReflection.TransferExtra.Sys109'].update(imports=[])),
        ('link', lambda p: p['claims']['158'].pop()),
        ('scope', lambda p: p['claims']['186'][0].update(target='1')),
        ('field', lambda p: p['claims']['178'][0].update(characteristic=31)),
        ('variable order', lambda p: p['claims']['162'][0]['variables'].reverse())]:
        changed = deepcopy(plan)
        mutate(changed)
        reject(label, check_map, serialized(changed), plan)
    print('8 altered source maps rejected')
    if raw is None:
        return
    check_record(inputs, raw, sha)
    reject('receipt digest', check_record, inputs, raw, '0'*64)
    c = args[0]
    r = c.unpack(raw)
    end = 'BReflection.TransferExtra.Sys109'
    for label, mutate in [
        ('trust', lambda x: x['identity']['flags'].remove('--trust=0')),
        ('version', lambda x: x['identity'].update(compiler='wrong')),
        ('missing case', lambda x: x['order'].remove(end)),
        ('source', lambda x: x['objects'][end].update(source='0'*64)),
        ('changed source', lambda x: x['objects'][end].update(final_source='0'*64)),
        ('changed object', lambda x: x['objects'][end].update(final_object='0'*64)),
        ('parent', lambda x: x['objects'][end].update(parents={})),
        ('inspection', lambda x: x['probes'].update(Audit000='0'*64)),
        ('exit', lambda x: x['exit'].update({'Kernel000.log':1})),
        ('hash', lambda x: x['hashes'].update({'Kernel000.log':'0'*64})),
        ('empty replay', lambda x: x['logs'].update({'Kernel000.log':''})),
        ('wrong replay', lambda x: x['logs'].update({'Kernel000.log':x['logs']['Kernel001.log']})),
        ('warning', lambda x: x['logs'].update({end+'.strict.log':'warning: invalid'})),
        ('forbidden axiom', lambda x: x['logs'].update({end+'.strict.log':
             x['logs'][end+'.strict.log'].replace('propext', 'sorryAx')})),
        ('missing audit', lambda x: x['logs'].update({'Audit000.log':''})),
        ('wrong audit', lambda x: x['logs'].update({'Audit000.log':x['logs']['Audit001.log']}))]:
        changed = deepcopy(r)
        mutate(changed)
        if label != 'hash':
            changed['hashes'] = {k:digest(text.encode()) for k,text in changed['logs'].items()}
        altered = c.encode(changed)
        reject(label, check_record, inputs, altered, digest(altered))
    print('17 altered receipts rejected')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=HERE.parents[1])
    p.add_argument('--verify', type=Path)
    p.add_argument('--sha')
    a = p.parse_args()
    test(prepare(a.repo.resolve()), a.verify.read_bytes() if a.verify else None, a.sha)
