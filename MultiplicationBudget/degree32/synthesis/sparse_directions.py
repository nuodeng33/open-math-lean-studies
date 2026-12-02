"""Check every remaining signed monomial direction of deficits 3 through 27."""
from two_support import ROOT,check,program
import json


def target(label):
    p=[0]*32+[1]
    p[int(label[3:-1])]=1 if label[-1]=='p' else -1
    return p


def main():
    centers=json.loads((ROOT/'sparse_direction_centers.json').read_text(encoding='utf-8'))
    required={f'bin{k}{s}' for k in range(5,30) for s in ('pn' if k%2==0 else 'p')}
    assert set(centers)==required
    tape=program()
    for label,x in centers.items():
        assert len(x)==6 and all(type(i) is int for i in x)
        check(tape,label,x,target(label))


if __name__=='__main__':
    main()
