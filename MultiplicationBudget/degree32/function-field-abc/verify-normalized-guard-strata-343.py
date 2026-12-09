from pathlib import Path
from fractions import Fraction
from sympy import Poly,symbols
from sympy.polys.agca.extensions import FiniteExtension
import json,time
b,r=symbols('b r')
p=10009
C={f:json.loads(Path('normalized-residuals-323.json').read_text())[f] for f in ('z','w','guard','A','D','S','Lplus2A')}
C['h17']=json.loads(Path('normalized-mod10009-raw-336.json').read_text())['h17']
G=Poly.from_list(json.loads(Path('normalized-mod10009-zw-projection-336.json').read_text()),r,modulus=p).gcd(
  Poly.from_list(json.loads(Path('normalized-mod10009-zh17-projection-336.json').read_text()),r,modulus=p))
def inr(terms):
 db=max(i for i,j,c in terms)
 dr=max(j for i,j,c in terms)
 m=[[0]*(dr+1) for i in range(db+1)]
 for i,j,c in terms:
  c=Fraction(c)
  m[db-i][dr-j]=c.numerator*pow(c.denominator,-1,p)%p
 return [Poly.from_list(row,r,modulus=p) for row in m]
v={name:inr(terms) for name,terms in C.items()}
for name,ts in C.items():
    for bb,rr in [(0,3337),(1,3337),(3,19)]:
        direct=0
        for i,j,c in ts:
            c=Fraction(c)
            direct+=c.numerator*pow(c.denominator,-1,p)*pow(bb,i,p)*pow(rr,j,p)
        dense=0
        for c in v[name]:
            dense=(dense*bb+int(c.eval(rr)))%p
        assert (direct-dense)%p==0
ff=G.factor_list()[1]
print('332 exact projection gcd degree',G.degree(),'factors',[(q.degree(),e) for q,e in ff],flush=True)
results=[]
counts={}
for q,e in ff:
    D=FiniteExtension(q)
    def trim(A):
        while A and not A[-1]: A.pop()
        return A
    def over(name): return trim([D.convert(F.rem(q).as_expr()) for F in reversed(v[name])])
    def qr(a,b):
        assert b
        a=a.copy()
        d=len(a)-len(b)
        if d<0:return [],a
        c=[D.zero]*(d+1)
        inv=D.one/b[-1]
        for i in range(d,-1,-1):
            u=a[i+len(b)-1]*inv
            c[i]=u
            if u:
                for j in range(len(b)-1): a[i+j]=a[i+j]-u*b[j]
        return trim(c),trim(a[:len(b)-1])
    def gcd(a,b):
        while b:a,b=b,qr(a,b)[1]
        if not a:return []
        return [x/a[-1] for x in a]
    z,w,h,g=(over(n) for n in ('z','w','h17','guard'))
    F=gcd(gcd(z,w),h)
    if len(F)>1:
        Der=trim([F[i]*D.convert(i) for i in range(1,len(F))])
        F0,rem=qr(F,gcd(F,Der))
        assert not rem
        groups={():F0}
        for label in ('A','D','S','Lplus2A'):
            new={}
            P=over(label)
            for t,B in groups.items():
                C0=gcd(B,P)
                C1,rem=qr(B,C0)
                assert not rem
                if len(C0)>1:new[t+(label,)]=C0
                if len(C1)>1:new[t]=C1
            groups=new
        for t,B in groups.items():
            print('339 GUARD FIBRE',q.degree(),q.as_expr(),t,[str(x) for x in B],flush=True)
            counts[t]=counts.get(t,0)+q.degree()*(len(B)-1)
    before=len(F)-1
    if not g:after=0
    elif not F:after=None
    else:
        while len(s:=gcd(F,g))>1:
            F,rm=qr(F,s)
            assert not rm
        after=len(F)-1
    results.append((q.degree(),e,before,after))
    if after:
        print("SURVIVOR",q.as_expr(),[str(c) for c in F],flush=True)
    print('332 exact finite-characteristic fiber before/after guard',results[-1],flush=True)
print('332 regular affine projection over GF(10009), not a characteristic-zero claim',results,flush=True)
assert len(results)==21 and all(row[-1]==0 for row in results)
print('339 distinct geometric exceptional centers by exact guard mask',counts,flush=True)
