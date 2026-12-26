"""Check prior-object identities and the scope of the eight printed rows."""
from pathlib import Path
import argparse
import base64
import copy
import zlib
import jobs as j


def reject(fn):
    try:
        fn()
    except ValueError:
        return
    raise RuntimeError("expected rejection")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archives',type=Path,default=j.ROOT.parent)
    args = parser.parse_args()
    p = j.inputs()
    job = j.Source(p,'table')
    job.check()
    if len(job.modules)!=302 or len(job.active)!=198:
        raise ValueError("incomplete printed proof graph")
    count = 0
    for k in ("1","6"):
        raw = (args.archives/'PrintedJ'/'Receipts'/('R'+k+'.b64')).read_bytes()
        r = j.parse(zlib.decompress(base64.b64decode(raw)))['receipt']
        j.require(j.sha(j.canonical(r))==p['receipt'][k], k)
        for m,o in r['objects'].items():
            d = job.modules[m]
            j.require(o['source']==d['source'] and j.oldproof(d,o)=='PrintedJ',m)
            for name in ['object','imports','artifacts']:
                j.require(j.oldproof(d,dict(o,**{name:'0'*64})) is None, name)
                count += 1
    for row in range(8):
        j.require('PrintedDense.R%d.Final'%row in job.modules, row)
        j.require(any(x.endswith('.R%d.printed_det'%row) for x in job.case['claims']),row)
    for key,wrong in [('inspection','0'*64),('active',197),('size',301),('mathlib',[])]:
        bad = copy.deepcopy(p)
        bad['cases']['table'][key] = wrong
        reject(lambda: j.Source(bad,'table'))
        count += 1
    saved = job.modules['PrintedDense.Table']['source']
    job.modules['PrintedDense.Table']['source'] = '0'*64
    reject(lambda: job.data('PrintedDense.Table'))
    job.modules['PrintedDense.Table']['source'] = saved
    reject(lambda: j.rel('PrintedDense/Other'))
    reject(lambda: j.clean(b'warning: missing evidence','test'))
    reject(lambda: j.clean(b'sorryAx','test'))
    reject(lambda: j.inspect(job,b''))
    count += 5
    expected = {0: (12,1220),3: (14,1334),4: (15,1342),5: (2,547),7: (30,1905)}
    repaired = {f'PrintedDense.R{i}.Part{k:02d}':n for i,(k,n) in expected.items()}
    j.require({m:d['balanced_end'] for m,d in job.modules.items() if 'balanced_end' in d} == repaired, 'correction scope')
    for m,n in repaired.items():
        source = job.data(m)
        fixed = (' %d :=\n  block_ok (by rw [entries_len]) (by rfl)' % n).encode()
        j.require(source.count(fixed)==1, m+' last proof')
        raw = source.replace(fixed, fixed.replace(b'entries_len]', b'entries_len];decide'))
        info = job.modules[m]
        j.require(j.sha(raw)==info['archived'], m+' unchanged numeric data')
        for key,wrong in [('source','0'*64),('archived','0'*64),('balanced_end',n+1)]:
            before = info[key]
            try:
                info[key] = wrong
                reject(lambda:job.data(m))
            finally:
                info[key] = before
            count += 1
    print(count,'negative checks passed')


if __name__=='__main__':
    main()
