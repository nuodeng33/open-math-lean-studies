from pickle import load
from flint import fmpq_poly,fmpz_mod_poly_ctx,ctx
ctx.threads=1
V0,_,_=load(open('/tmp/mf25-resonance-infinity-J-only-centers.pkl','rb'))
O=load(open('/tmp/mf25-resonance-infinity-J-only-finite-odd-exact.pkl','rb'))
F,B=next((F,B) for F,B in O if len(F)==62)
P=fmpq_poly(F);b=-fmpq_poly(B[1])/2
assert not (b*b-fmpq_poly(B[0]))%P
p=65537;Q=fmpz_mod_poly_ctx(p);r=49736
R=Q(F);assert not R(r) and R.derivative()(r)
def cv(v):return int(v.numerator)*pow(int(v.denominator),-1,p)%p
b=Q([cv(v) for v in b])(r)
def row(U):
 Z={}
 for (i,j,k),v in U.items():Z[k]=(Z.get(k,0)+cv(v)*pow(int(b),i,p)*pow(r,j,p))%p
 return Q([Z.get(k,0)for k in range(1+max(Z))])
A,D=map(row,V0[1:3])
assert [A.degree(),D.degree()]==[max(e[2]for e in V0[i])for i in (1,2)]
assert A.gcd(D).degree()==0
print('full leading J q degrees',A.degree(),D.degree(),'exact witness prime, r,b:',p,r,int(b),'mod gcd degree 0',flush=True)
