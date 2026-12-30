"""Re-root at a real reflection. Build labelled forests via a distinguished leaf.
The only external data are the finite group tables in tables.json.
This independent modular evaluation uses the normalized tree formula in
https://rstation.ai/problems/hodge_conjecture/papers/66, section 4.
"""
import json
import math
from itertools import product
from pathlib import Path
import numpy as np


def test(row, B, C, R, p, count=13):
    B, C, R = B-1, C-1, R-1
    n = row["group_order"]
    def inv(a):
        return pow(int(a), -1, p)

    j = next(x for x in range(1, p) if (x*x+1) % p == 0)
    assert p**2*max(225, len(row["sizes"])) < 2**62
    sizes = np.asarray(row["sizes"], dtype=np.int64) % p
    chars = np.asarray(row["characters"], dtype=np.int64)
    values = (chars[:,:,0] + j*chars[:,:,1]) % p
    conjugate = (chars[:,:,0] - j*chars[:,:,1]) % p
    dims = values[:,0]
    transform = (values * sizes % p) * np.array([inv(t) for t in dims])[:,None] % p
    restore = (conjugate.T * dims % p) * inv(n) % p
    assert np.array_equal(transform @ restore % p, np.eye(len(dims), dtype=np.int64))

    def wt(m):
        return sum(a*i*(len(m)-i) for i,a in enumerate(m))*inv(2*len(m)**2) % p
    w = np.array([wt(m) for m in row["spectra"]], dtype=np.int64)
    assert w[R] == inv(8) and 3 <= count <= 16
    fact = [math.factorial(i) % p for i in range(16)]
    fi = [inv(x) for x in fact]
    powers = [np.ones(len(dims), dtype=np.int64)]
    for _ in range(15):
        powers.append(powers[-1]*w % p)

    # The state is (number of reflections remaining, B left, C left).
    # Entry m,l holds a table indexed by total psi degree and irrep.
    F = {}
    for l in sorted(product(range(count),range(2),range(2)), key=sum):
        k = sum(l)
        if k == 0:
            continue
        if k == 1:
            a = [R,B,C][l.index(1)]
            F[1,l] = np.stack([(powers[t][a]*fi[t] % p*fi[t] % p)*transform[:,a] % p for t in range(count)])
            continue
        # Force the first available label into one subtree, partition the rest.
        pivot = next(a for a,u in enumerate(l) if u)
        cut = tuple(m-int(a==pivot) for a,m in enumerate(l))
        for m in range(2,k+1):
            F[m,l]=np.zeros((count-k+m,len(dims)),dtype=np.int64)
        for s in product(*(range(v+1) for v in cut)):
            h = tuple(a-b for a,b in zip(cut,s))
            if not sum(h):
                continue
            fst = tuple(a-b for a,b in zip(l,h))
            coeff = math.prod(math.comb(a,b) for a,b in zip(cut,s))
            T0=F[1,fst]
            for q in range(1,1+sum(h)):
                left=F[q,h]
                out=F[q+1,l]
                for u in range(len(out)):
                    out[u:] += (coeff*T0[u] % p)*left[:len(out)-u] % p
        bare=np.zeros((k-1,len(dims)),dtype=np.int64)
        for m in range(2,k+1):
            forest=F[m,l] % p
            for a in range(m-1):
                bare[a] += (fact[m-2]*fi[a] % p)*forest[m-2-a]
        bare = bare % p @ restore.T % p
        if k==count+1:
            t = sum(int(bare[a,R])*int(powers[a][R])*fi[a] for a in range(count))
            return (t*fact[count-1]*int(sizes[R])*inv(n))%p

        branch=np.zeros((count+1-k,len(dims)),dtype=np.int64)
        for b in range(count+1-k):
            for a,x in enumerate(bare):
                coeff=fi[a]*fi[b]**2*inv(a+b+1) % p
                branch[b] -= (x*powers[a+b+1] % p)*coeff % p
        F[1,l] = branch % p @ transform.T % p
    raise AssertionError("root")

def main():
    data = json.loads(Path(__file__).with_name("tables.json").read_text("utf8"))
    for p in [65537,1000033,1000037]:
        assert all(p%d for d in range(2,math.isqrt(p)+1))
        full = test(data["E8"],5,170,26,p)
        line = test(data["D6"],30,24,11,p)
        plane = test(data["D4"],26,7,2,p)
        small = (full - line*pow(4,-1,p)+plane*5*pow(96,-1,p))%p
        print(p,full,line,plane,small,flush=True)
        assert full == 3246598277913991*pow(131072,-1,p)%p
        assert line == 4930428179020773*pow(16384,-1,p)%p
        assert plane == 4145901784242933*pow(4096,-1,p)%p
        assert small == 144325306125*pow(64,-1,p)%p

        values = []
        for b,c,r,n,d in [(5,28,11,352275,512),(5,66,11,12329625,512),
                          (66,90,7,2135,98304),(66,66,8,181475,2304),
                          (9,66,9,2956975,131072),(9,9,10,2956975,393216)]:
            v = test(data['E8'],b,c,26,p,r)
            assert v == n*pow(d,-1,p)%p
            values.append(v)
        print('extra',*values)
        a = test(data["E8"],5,5,26,p,16)
        b = test(data["D6"],30,30,11,p,16)
        c = test(data["D4"],26,26,2,p,16)
        ctl=(a-b*pow(4,-1,p)+c*5*pow(96,-1,p))%p
        assert ctl == 397638736144650 % p
        print('control 67',ctl)
    t = data['E8']
    signs = [row for row in t['characters']
             if set(map(tuple,row)) == {(1,0),(-1,0)} and row[25][0] == 1]
    assert len(signs) == 1
    assert len(t['spectra']) == len(signs[0]) == 224
    equal = []
    active = []
    for i,(u,sig) in enumerate(zip(t['spectra'],signs[0]),1):
        c = 8-u[0]
        n = len(u)
        diff = abs(sum((n-2*j)*v for j,v in enumerate(u) if j))
        if sig[0] == -1:
            assert diff <= n*(c-4)
            if diff == n*(c-4):
                assert c%2 == 0
                equal.append(i)
            if c == 4:
                active.append(i)
        else:
            assert not diff
    assert active == [5]
    print("Equality in the imaginary local estimate:",equal)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
