from math import lcm
import pickle
from sympy import QQ, Poly, Rational, symbols
from sympy.polys.rings import ring
from functools import reduce
from flint import fmpz_mpoly_ctx
r,b,k=symbols('r b k')
C=fmpz_mpoly_ctx.get(('r','b','k'))
with open('mf749-wall-bounded-exact-projection.pkl','rb') as f:P,G=pickle.load(f)
with open('mf750-wall-bounded-k-resultants.pkl','rb') as f:T=[C.from_dict(d) for d in pickle.load(f)]
with open('mf754-wall-bounded-common-curve-r-guards.pkl','rb') as f:OD=pickle.load(f)
F=next(ff for ff,e in T[1].factor()[1] if ff.degrees()==(11,6,0))
QD=next(Z for Z in OD if max(i for i,j,k in Z)==29)
Q=Poly.from_dict({(i,):int(c) for (i,j,k),c in QD.items()},r,domain=QQ)
K=QQ.alg_field_from_poly(Q.monic(),alias='theta')
R,B=ring(b,K)
PW=[K.unit**i for i in range(max(i for i,j,k in F.to_dict())+1)]
SS={}
for (i,j,k0),c in F.to_dict().items():
 assert k0==0
 SS[(j,)]=SS.get((j,),K.zero)+K.convert(int(c))*PW[i]
F0=Poly.from_dict(SS,b,domain=K)
print('r29 plane factor b degree',F0.degree(),flush=True)
fs=F0.factor_list()[1]
print('r29 exact b factor degrees',[(z.degree(),m) for z,m in fs],flush=True)

assert sorted((g.degree(),mult) for g,mult in fs)==[(1,1),(5,1)]
B1=next(g for g,m in fs if g.degree()==1)
beta=-B1.rep.to_list()[1]/B1.rep.to_list()[0]
with open('mf758-r29-b1-field.pkl','wb') as f:
 pickle.dump(([str(c) for c in Q.all_coeffs()], [str(c) for c in beta.to_list()]),f)
print('r29 b1 exact K-coefficients cached',flush=True)
