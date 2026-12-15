"""Export weighted Jacobians over F_p to the exact projective-plane test."""
from random import Random
from pathlib import Path
import runpy
import contextlib
import sys

P = 998244353
with contextlib.redirect_stdout(sys.stderr):
    aa = runpy.run_path(str(Path(__file__).resolve().parents[1]/"J44AA"/"verify-joint-polar.py"))
T = aa["tags"]
assert T == [3,*range(5,31)]
for key in "ABC":
    W = ([2,3,5,2,3,6,7,9,2,3,4,4,8,10,11,12,13,14,15,16,4,8,12,14,15,20,24]
         if key == "A" else
         [2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11]+
         ([12,16,18,19,20,24] if key == "B" else [16,20,22,23,24,20]))
    target = [32-i for i in T]
    D = sum(target)-sum(W)
    print(key, D)
    rng = Random(2601215)
    for w in W+target*2:
        print(w, *[rng.randrange(P) for _ in range(3)])
    g = aa['values'](key, aa['vs'][:-1])[0]
    code = []
    def var(i):
        return tuple(int(i==j) for j in range(27))
    mono = {var(-1):0}
    mono.update({var(i):i+1 for i in range(27)})
    def index(m):
        if m not in mono:
            i = next(i for i, z in enumerate(m) if z)
            rest = list(m)
            rest[i] -= 1
            code.append((i+1,index(tuple(rest))))
            mono[m] = len(mono)
            assert len(mono) == len(code)+28
        return mono[m]
    terms = []
    for i, j in enumerate(T):
        row = aa["c"](g,j)
        for l in range(27):
            for e, c in row.derivative(l).to_dict().items():
                assert e[-1]==0 and sum(w*b for w,b in zip(W,e)) == target[i]-W[l]
                assert c.denominator == 1 and abs(c) < 100000
                terms.append((27*i+l,index(e[:-1]),int(c)))
    print(len(code),len(terms))
    for a in code+terms:
        print(*a)
    # Rank after restricting to the four exceptional loci of image dimension 24.
    from flint import nmod_mat
    for cond in (("AB", "A", "B") if key == "A" else (("C",) if key == "C" else ())):
        rng=Random(2601215);pt=[rng.randrange(1,P) for _ in range(27)]
        def basis(d):
            return [d.get(i,0)%P for i in range(27)]
        extra=[]
        if "A" in cond:
            pt[0]=(pt[3]-pt[8])%P
            extra.append(basis({0:1,3:-1,8:1}))
        if "B" in cond:
            pt[1]=(pt[4]-pt[9])%P
            extra.append(basis({1:1,4:-1,9:1}))
        if cond in ('A','B'):
            pt[26]=pt[25]*pt[21]*pow(pt[20],-1,P)%P
            extra.append(basis({26:pt[20],20:pt[26],25:-pt[21],21:-pt[25]}))
        if cond=='C':
            pt[17]=pt[18]=0
            extra=[basis({17:1}),basis({18:1})]
        mono=[1]+pt
        for i,j in code:mono.append(mono[i]*mono[j]%P)
        J=[[0]*27 for _ in range(27)]
        for c,i,b in terms:J[c//27][c%27]=(J[c//27][c%27]+b*mono[i])%P

        assert nmod_mat(J+extra,P).rank() == 26
        print(key, cond, "restricted rank 24", file=sys.stderr)
