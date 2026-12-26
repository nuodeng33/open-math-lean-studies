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
    print(count,'negative checks passed')


if __name__=='__main__':
    main()
