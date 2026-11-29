"""3-local feasibility on complete sorted chambers, modulo proper-face maxima.

The invariance subgroup is AGL(1,5) x S2, of order 40, a unit modulo 3.
Each seed is split into up to 126 nonsymmetric H-orbits, and each column
must cancel its mixed walls on all 126 H-inequivalent braid chambers.
Top Möbius coefficients are computed on Boolean rays. For a wall-free
combination the top coefficient gives the coefficient of the full MAX7
modulo proper subset maxima. A solution modulo 3 alone is only a filter.
"""

from itertools import product
import argparse
import json
import numpy as np
from cone_search import PERMS, EDGES, PAIR_FORM, ROW, encode, input_certificate, weighted_extensions

PERMS32 = PERMS.astype(np.int32)
PLACE = np.power(7, np.arange(7), dtype=np.int32)
PERM_INDEX = np.zeros(7**7, dtype=np.int32)
PERM_INDEX[PERMS32 @ PLACE] = ROW


def chamber_indices():
    group = np.array([[*((a*i+b) % 5 for i in range(5)), 5+swap, 6-swap]
                      for a,b,swap in product(range(1,5), range(5), range(2))])
    unseen = set(range(len(PERMS)))
    reps = []
    while unseen:
        i = min(unseen)
        reps.append(i)
        unseen.difference_update(PERM_INDEX[PERMS32[i][group] @ PLACE].tolist())
    right = PERMS32[reps]
    left = np.argsort(right)
    chambers = right[:, group]
    idx = np.asarray([PERM_INDEX[chambers[:, :, a] @ PLACE] for a in left])
    assert idx.shape == (126, 126, 40)
    return idx


def shape_wall(left, right):
    a = sum(PAIR_FORM[i] for i in left)
    b = sum(PAIR_FORM[i] for i in right)
    g = np.cumsum((b-a)[:, :0:-1], axis=1)
    mixed = (g.min(axis=1) < 0) & (g.max(axis=1) > 0)
    g = g[mixed]
    s = np.gcd.reduce(np.abs(g), axis=1)
    first = np.argmax(g!=0, axis=1)
    sign = np.where(g[np.arange(len(g)), first] < 0, -1, 1)
    prim = (g // s[:,None]) * sign[:,None]
    packed = np.zeros(len(prim), dtype=np.int64)
    for c in range(6):
        packed = 65*packed + (prim[:,c]+32)
    key, coef = np.zeros(len(a), dtype=np.int64), np.zeros(len(a), dtype=np.int32)
    key[mixed], coef[mixed] = packed + 1, s
    return key, coef


def top(left, right):
    ans = 0
    for mask in range(128):
        v = [int(bool(mask & ((1<<i) | (1<<j)))) for i,j in EDGES]
        ans += (-1)**(7-mask.bit_count()) * max(sum(v[i] for i in left), sum(v[i] for i in right))
    return ans


def plus(v,w):
    a,b = v
    c,d = w
    neither_v, neither_w = ~(a|b), ~(c|d)
    return (a & neither_w) | (neither_v & c) | (b & d), (b & neither_w) | (neither_v & d) | (a & c)


def scale_to_one(v):
    k = (v[0] | v[1]).bit_length()-1
    return (k,v) if (v[0]>>k)&1 else (k,(v[1],v[0]))


def dot3(v,w):
    return ((v[0]&w[0]).bit_count() + (v[1]&w[1]).bit_count() +
            2*(v[1]&w[0]).bit_count() + 2*(v[0]&w[1]).bit_count()) % 3


def test(num_extended, num_chambers, cert_path=None, read_cert=None, stride=1):
    table = chamber_indices()[:, :num_chambers]
    rows = {}
    basis = {}
    shape_list = [tuple(map(encode, t["pair"])) for t in input_certificate()["terms"]]
    shape_list += list(weighted_extensions())[::stride][:num_extended]
    shift = (65**6+2)*np.arange(num_chambers, dtype=np.int64)[:,None]
    total = 0
    if read_cert:
        with open(read_cert, encoding="utf-8") as stream:
            cert = json.load(stream)
        if [num_extended,num_chambers,stride] != cert["config"]:
            raise ValueError("wrong verification configuration")
        witness = {k:c for k,c in cert["rows"]}
    for i,(l,r) in enumerate(shape_list):
        wk, wc = shape_wall(l,r)
        signal = (40*top(l,r))%3
        for perm in table:
            total += 1
            coeff=wc[perm]
            valid=coeff%3!=0
            keys=(wk[perm]+shift)[valid]
            vals=coeff[valid]
            z=np.argsort(keys)
            keys,vals=keys[z],vals[z]
            bit=[int(signal == 1), int(signal == 2)]
            check=signal
            if len(keys)>0:
                starts=np.r_[0, np.flatnonzero(keys[1:] != keys[:-1])+1]
                grouped=np.add.reduceat(vals,starts)%3
                for k,c in zip(keys[starts][grouped!=0].tolist(), grouped[grouped!=0].tolist()):
                    if read_cert:
                        check += c*witness.get(k,0)
                        continue
                    j=rows.setdefault(k,len(rows)+1)
                    bit[c-1] |= 1 << j
            if read_cert:
                if check % 3:
                    raise AssertionError(f"Invalid certificate on orbit {total}")
                continue
            v=bit
            while v[0]|v[1]:
                k,v=scale_to_one(v)
                if k == 0:
                    print("mod 3 feasible, needs exact lifting;",i+1,"seeds and",total,"columns;",len(rows),"wall rows",flush=True)
                    return
                if k not in basis:
                    basis[k]=v
                    break
                b=basis[k]
                v=plus(v,(b[1],b[0]))
        if i==56:
            print("published family", total, "columns",len(basis),"rank",len(rows),"distinct wall constraints",flush=True)
    if read_cert:
        print("Independent pairing replay verified:",total,"columns.")
        return
    print("mod 3 INFEASIBLE after",len(shape_list),"seeds",total,"H-orbit columns;",
          len(basis),"rank;",len(rows),"wall rows;",num_chambers,"of 126 complete chambers.")
    if cert_path:
        dual=[1,0]
        invrows={v:k for k,v in rows.items()}
        support=[]
        for p,vec in sorted(basis.items()):
            c=(-dot3(vec,dual))%3
            if c:
                dual[c-1] |= 1<<p
                support.append((invrows[p],c))
        assert all(dot3(dual,v)==0 for v in basis.values())
        with open(cert_path,"w",encoding="utf-8") as stream:
            json.dump({"config":[num_extended,num_chambers,stride],"rows":support},stream,separators=(",",":"))
        print("dual support",len(support),"(plus top row)")


if __name__ == "__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--extra",type=int,default=0)
    cli.add_argument("--chambers",type=int,choices=range(1,127),default=126)
    cli.add_argument("--stride",type=int,default=1)
    cli.add_argument("--cert")
    cli.add_argument("--replay")
    a=cli.parse_args()
    test(a.extra,a.chambers,a.cert,a.replay,a.stride)
