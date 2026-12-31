"""Small exact cross-checks for notes 05, 07 and 10. Standard library only.
No motivic comparison theorem or Hodge statement is tested by this program.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from fractions import Fraction as F
from math import comb, lcm

if not __debug__:
    raise SystemExit("Use Python without -O")

def flip(acc, key):
    if key in acc:
        acc.remove(key)
    else:
        acc.add(key)

def matchings(ids):
    if not ids:
        yield ()
        return
    a = ids[0]
    for j in range(1, len(ids)):
        for tail in matchings(ids[1:j]+ids[j+1:]):
            yield ((a, ids[j]),)+tail

def sum_form(m, letters, edges, order=False):
    indices = tuple(range(m))
    ans = set()
    for fixed in permutations(indices, len(letters)):
        if order and fixed[1]>fixed[2]:
            continue
        row = [None]*m
        for i, a in zip(fixed, letters):
            row[i] = a
        for pairs in matchings(tuple(i for i in indices if i not in fixed)):
            for es in product(edges, repeat=len(pairs)):
                for (a,b),e in zip(pairs,es):
                    if e=='D':
                        row[a], row[b] = b,a
                    else:
                        row[a],row[b] = e
                flip(ans, tuple(row))
    return ans

def H(forms):
    ans = set()
    for key in forms:
        for i, x in enumerate(key):
            if x in ('1','f'):
                k = list(key)
                k[i] = {'1':'h','f':'p'}[x]
                flip(ans,tuple(k))
    return ans

def T_on_free(forms,d):
    ans = set()
    for key in forms:
        ids = [i for i,t in enumerate(key) if t in ('f','1')]
        if d&1:
            for i in ids:
                if key[i]=='1':
                    v = list(key)
                    v[i] = 'p'
                    flip(ans,tuple(v))
        for i,j in combinations(ids,2):
            v = list(key)
            for z in (i,j):
                v[z] = {'1':'h','f':'p'}[key[z]]
            flip(ans,tuple(v))
    return ans

def check_free_slots(m):
    D = ('D',)
    G = ('D','p1','1p')
    W = G+('fh','hf')
    B0 = sum_form(m,'1',G)
    B1 = sum_form(m,'p11',G,True)
    alpha = sum_form(m,'1',W)
    Cf = sum_form(m,'f11',D,True)
    assert alpha ^ B0 ^ B1 == H(Cf)
    delta = sum_form(m,'f',D) ^ sum_form(m,'f',G)
    assert delta==sum_form(m,'fp1',D)
    R = H(sum_form(m,'p11',D,True))
    assert R==sum_form(m,'p1h',D)
    O = sum_form(m,'p1h',D,True)
    M = sum_form(m,'fhh',D,True)
    assert O ^ M == H(sum_form(m,'f1h',D,True))
    assert T_on_free(Cf,0) == M ^ R
    assert T_on_free(Cf,1) == M ^ R ^ delta
    print(f'formal mod-2 slot expansions PASS m={m} terms={len(Cf)}')

def subset_masks(n,r):
    return [sum(1<<i for i in ids) for ids in combinations(range(n),r)]

def bits(j):
    while j:
        a = j&-j
        yield a
        j ^= a

def matrix_check(q,d):
    x = (1<<q)-1
    y = x<<q
    rows,cols = subset_masks(2*q,q),subset_masks(2*q,q-1)
    def v(key):return (key&y).bit_count()
    w = {b:(d if b&y else 1) for b in bits(x|y)}
    m = lcm(*(d**(j-1)*j*(j-1) for j in range(2,q+1)))
    assert m==lcm(*(d**k*k*comb(q,k) for k in range(1,q)))
    pull = {}
    for a in cols:
        drop = next(bits(y&~a))
        row, seen = {},defaultdict(int)
        for j in rows:
            if j&drop:
                continue
            k = (j&~a).bit_count()
            value = F((-1)**(k-1)*d**v(a),d**v(j)*k*comb(q,k))
            assert m%value.denominator==0
            row[j] = value
            for b in bits(j):
                seen[j^b] += w[b]*value
        assert {a:1}=={i:z for i,z in seen.items() if z}
        pull[a]=row
    for k in range(1,q):
        anchor = (1<<(q-k))-1
        target = {anchor | (r<<q):1 for r in subset_masks(q,k)}
        target[y] = -(-d)**(q-k)
        lift = {a:sum(row.get(j,0)*t for j,t in target.items()) for a,row in pull.items()}
        assert all(sum(w[b]*lift[j^b] for b in bits(j))==target.get(j,0) for j in rows)
        assert lift[(1<<(q-1))-1] == F((-1)**(k-1)*(q-k),q*k*d**k)
        if k==q-1:
            assert lift[(1<<(q-1))-1].denominator == d**(q-1)*q*(q-1)
    return m

def table_check(q):
    def col(r):
        a,b,c,w = r
        return a+b,q*a+c,q*a+w,q*b+c,q*b+w,q*c+q*w
    def read(x):
        ab,ac,aw,bc,bw,cw=x
        return ac-aw-bc+bw,cw-q*(bc+aw)+q*q*ab,ac-bc-q*ab
    for r in product(range(-2,3),repeat=4):
        assert read(col(r))==(0,0,-2*q*r[1])
    for x in product((-1,0,1),repeat=6):
        f,g,t=read(x)
        ab,ac,aw,bc,_,_=x
        c=col((ab,0,bc,aw-ac+bc))
        lift=(0,t,t,0,f,g+t*q)
        assert x==tuple(i+j for i,j in zip(c,lift))
    assert col((1,-1,q,q))==(0,2*q,2*q,0,0,2*q*q)

if __name__=='__main__':
    for m in (3,5,7,9):
        check_free_slots(m)
    for q in (2,3,4,5):
        exps = [matrix_check(q,d) for d in (1,2,3,4)]
        print(f'weighted incidence PASS q={q} exponents={exps}')
    for q in range(1,23):table_check(q)
    print('integral normal form PASS q=1..22')
