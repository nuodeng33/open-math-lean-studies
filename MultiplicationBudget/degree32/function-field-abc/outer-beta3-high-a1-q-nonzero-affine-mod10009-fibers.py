from pathlib import Path
from sympy import Poly,symbols
from sympy.polys.agca.extensions import FiniteExtension
import json, time
b,r=symbols('b r')
p=10009
P=Path('mf285-projection-guard-data.json')
data=json.loads(P.read_text())
G=Poly.from_list(data['gcd'],r,modulus=p)
u=Poly.from_list(data['zw'],r,modulus=p)
v=Poly.from_list(data['zt'],r,modulus=p)
assert u.gcd(v)==G
C={n:json.loads(Path('mf285-input-'+n+'.json').read_text()) for n in ('z','w','h17','guard')}
# A real affine zero must project to one of these components, regardless of degree loss.
result=[]
for q,e in G.factor_list()[1]:
    start=time.monotonic()
    D=FiniteExtension(q)
    sr=D.generator
    def evalue(coefs):
        # Polynomial division in GF(p)[r] before conversion avoids repeated extension operations.
        R=Poly.from_list(coefs[::-1],r,modulus=p).rem(q)
        return D.convert(R.as_expr())
    def trim(A):
        while A and not A[-1]: A.pop()
        return A
    def over(name): return trim([evalue(f) for f in C[name]])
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
    polys=[over(n) for n in ('z','w','h17','guard')]
    a,c,h,g=polys
    print('286 extension',q.degree(),e,'b degrees',[len(u)-1 for u in polys],flush=True)
    F=gcd(gcd(a,c),h)
    before=len(F)-1
    if not g:
        after=0
    elif not F:
        after=None
    else:
        while len(s:=gcd(F,g))>1:
            F,rm=qr(F,s)
            assert not rm
        after=len(F)-1
    result.append((q.degree(),e,str(before),after))
    print('286 affine gcd before/after guards',before,after,'work seconds',round(time.monotonic()-start,2),flush=True)
assert all(after == 0 for _,_,_,after in result)
print('286 checked GF(10009) algebraic-closure affine fibers; not a char-0 certificate',result,flush=True)
