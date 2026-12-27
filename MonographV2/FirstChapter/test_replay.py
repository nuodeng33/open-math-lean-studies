"""Reject altered reports in memory without invoking Lean."""
import argparse
from copy import deepcopy
from pathlib import Path
import replay as r


def main(repo):
    index = r.checked(repo)
    driver, parent, sources = r.upstream(repo)
    logs = {step:(r.HERE/(m+'.'+step+'.log')).read_text('utf8') for step,m in (
        ('strict',r.NAME),('audit',r.AUDIT),('kernel',r.NAME))}
    for label in ('source parent','object','audit input','exit','log','warning',
                  'silent replay','wrong replay','missing claim','axiom','audit rows','duplicate'):
        records = deepcopy(index['records'])
        text = logs.copy()
        if label == 'source parent':
            records['strict']['parents'] = {}
        elif label == 'object':
            records['kernel']['object'] = '0'*64
        elif label == 'audit input':
            records['audit']['parents'] = {}
        elif label == 'exit':
            records['strict']['exit'] = 1
        elif label == 'log':
            records['kernel']['log'] = '0'*64
        elif label == 'warning':
            text['audit'] += 'warning: unacceptable'
        elif label == 'silent replay':
            text['kernel'] = ''
        elif label == 'wrong replay':
            text['kernel'] = 'replaying ' + r.PARENT + '\n'
        elif label == 'missing claim':
            text['strict'] = text['strict'].replace('uniform_secant_inverse','missing')
        elif label == 'axiom':
            text['audit'] = text['audit'].replace('propext','outside')
        elif label == 'audit rows':
            text['audit'] = text['audit'].replace('V2MODULE','V2CHANGED')
        else:
            text['strict'] *= 2
        if label != 'log':
            for k,b in text.items():
                records[k]['log'] = r.sha(b.encode())
        try:
            r.verify(driver,parent,sources,r.HERE,records,text)
        except ValueError:
            continue
        raise RuntimeError('accepted '+label)
    print('FirstChapter rejected 12 altered logs or records.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=r.HERE.parents[1])
    main(p.parse_args().repo.resolve())
