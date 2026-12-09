from fractions import Fraction as Fr
from sympy import Poly,QQ,symbols
from pathlib import Path
from itertools import combinations
import json,sys
data=json.loads(Path(sys.argv[1]).read_text())
U=symbols('U')
def convex_hull(points):
    def part(P):
        h=[]
        for z in P:
            while len(h)>1:
                x,y=h[-2:]
                if (y[0]-x[0])*(z[1]-x[1])-(y[1]-x[1])*(z[0]-x[0])>0:break
                h.pop()
            h.append(z)
        return h
    P=sorted(points)
    return part(P)[:-1]+part(P[::-1])[:-1]
def terms(F,p,q):
    peak=max(i*p+j*q for i,j in F)
    return sorted((i,j) for i,j in F if i*p+j*q==peak)
def slopes(F):
    h=convex_hull(F); good=set()
    for x,y in combinations(h,2):
        if x[0]==y[0]:continue
        f=Fr(x[1]-y[1],y[0]-x[0])
        if f>0 and len(terms(F,f.numerator,f.denominator))>1:good.add(f)
    return sorted(good)
def initial(F,p,q):
    L=terms(F,p,q); i0,j0=L[0]
    assert all((i-i0)%q==0 and j-j0==-p*((i-i0)//q) for i,j in L)
    return Poly.from_dict({((i-i0)//q,):F[i,j] for i,j in L},(U,),domain=QQ)
Z,W=({(i,j):QQ(c) for i,j,c in data[n]} for n in ('z','w'))
sz,sw=slopes(Z),slopes(W)
print('325 slopes Z',[(f.numerator,f.denominator) for f in sz])
print('325 slopes W',[(f.numerator,f.denominator) for f in sw])
for f in sorted(set(sz)&set(sw)):
    P=initial(Z,f.numerator,f.denominator)
    Q=initial(W,f.numerator,f.denominator)
    G=P.gcd(Q)
    assert G.eval(0)!=0
    print('325 joint',str(f),'initial exponents',[P.degree(),Q.degree()],'gcd',str(G.as_expr()),'factors',[(str(q.as_expr()),e) for q,e in G.factor_list()[1]])
