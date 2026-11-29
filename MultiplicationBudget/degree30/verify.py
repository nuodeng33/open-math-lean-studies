"""Verify degree-30 local coverage with outward-rounded integer intervals.

No external dependencies. Every interval endpoint is an integer times 2^-80.
Columns of J are exact first variations w.r.t. the 31 independent real
parameters. The remaining four scalar parameters stay at their given centers.
"""
from pathlib import Path
import json

DEN = 1 << 80
ZERO = (0,0)
ONE = (DEN,DEN)
OPS = ((1,1),(2,2),(3,3),(2,4),(5,5),(5,6))

def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def mul(a,b):
    terms = [x*y for x in a for y in b]
    return min(terms)//DEN, -((-max(terms))//DEN)
def bound(a): return max(abs(a[0]),abs(a[1]))
def const(v,pow2):
    assert 0 <= pow2 <= 80
    scaled=v*(DEN >> pow2)
    return scaled, scaled

def polynomial_jets(params,col,ops=OPS,degrees=(0,1,2,4,8,10,20,30)):
    """Evaluate monic product registers and their linear readout in wire order."""
    z=(ZERO,ZERO); one=(ONE,ZERO)
    pol=[[one],[z,one]]
    def plus(a,b):return add(a[0],b[0]),add(a[1],b[1])
    def times(a,b):return mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))
    def accumulated(target,c,term):
        for i,b in enumerate(term):target[i]=plus(target[i],times(c,b))
    def parameter(k):return params[k],(ONE if k==col else ZERO)
    cursor=0
    for l,r in ops:
        factors=[]
        for t in (l,r):
            f=pol[t].copy()
            for j in range(1,t):
                accumulated(f,parameter(cursor),pol[j]);cursor+=1
            factors.append(f)
        a,b=factors
        p=[z]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,u in enumerate(b):p[i+j]=plus(p[i+j],times(v,u))
        pol.append(p)
    assert tuple(len(p)-1 for p in pol)==degrees and cursor+len(pol)==len(params)
    out=[z]*(degrees[-1]+1)
    for i,p in enumerate(pol):accumulated(out,parameter(cursor+i),p)
    return out

def invertible_mod(A,p):
    m=[[x%p for x in row] for row in A]
    for k in range(len(A)):
        t=next((i for i in range(k,len(m)) if m[i][k]),None)
        if t is None:return False
        m[k],m[t]=m[t],m[k]
        a=pow(m[k][k],-1,p)
        for i in range(k+1,len(m)):
            z=m[i][k]*a
            m[i]=[(x-z*y)%p for x,y in zip(m[i],m[k])]
    return True

def dot(a,b):
    s=ZERO
    for u,v in zip(a,b):s=add(s,mul(u,v))
    return s

def verify(data):
    assert data['degree']==30 and tuple(map(tuple,data['left_right']))==OPS
    active=data['index']
    assert len(active)==31 and len(set(active))==31 and all(0<=i<35 for i in active)
    center=[const(x,data['precision_bits']) for x in data['center']]
    assert len(center)==35
    radius=const(1,data['radius_bits'])
    target=const(1,data['target_radius_bits'])
    box=[add(a,(-radius[0],radius[1])) if k in active else a for k,a in enumerate(center)]
    raw=data['preconditioner'];assert len(raw)==31 and all(len(r)==31 for r in raw)
    assert invertible_mod(raw,101)
    R=[[const(x,data['precision_bits']) for x in row] for row in raw]
    v=[t[0] for t in polynomial_jets(center,None)]; v[-1]=add(v[-1],neg(ONE))
    jac=[[c[1] for c in polynomial_jets(box,k)] for k in active]  # columns
    center_error=max(bound(dot(row,v)) for row in R)
    normR=max(sum(bound(c) for c in row) for row in R)
    lip=max(sum(bound(add(ONE if i==j else ZERO,neg(dot(row,col))))
                for j,col in enumerate(jac)) for i,row in enumerate(R))
    total=center_error+mul((0,normR),target)[1]+mul(radius,(0,lip))[1]
    assert lip < DEN, ('contraction fails',lip/DEN)
    assert total < radius[1], ('cube invariance fails',total/DEN,radius[1]/DEN)
    print('31 x 31 rational preconditioner is nonsingular modulo 101 after clearing denominators.')
    print('Lipschitz upper bound',lip,'/ 2^80')
    print('Center image displacement bound',center_error,'/ 2^80')
    print('Worst-case image displacement',total,'/ 2^80 <',radius[1],'/ 2^80')
    print('Verified target radius = 2^(-'+str(data['target_radius_bits'])+').')
    return lip,total

if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('certificate.json').read_text()))
