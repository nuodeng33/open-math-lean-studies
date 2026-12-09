"""Recover q,g or exclude joint affine-s loss over the exact b-quadratic."""
from pathlib import Path
s=Path(__file__).with_name('mf25-p0-Wzero-regular-dimensional.py').read_text()
exec(s[:s.index('K=ev(G)')])
def c(D,j,k):
 return {i[:j]+(0,)+i[j+1:]:a for i,a in D.items() if i[j]==k}
T1,T0=[ev(c(H[17],4,i)) for i in (1,0)]
X,Y=[ev(c(H[23],2,i)) for i in (1,0)]
print('s23 two coefficients gcd degree',X.gcd(Y).total_degree(),flush=True)
P0=[X,Y]
for n in (19,18,15):
 for j in (0,1):
  H0=c(H[n],2,j)
  P0.append(T1*ev(c(H0,4,0))-T0*ev(c(H0,4,1)))
v=S.Symbol('inv')
Z=[x.as_expr() for x in P0]
Z.append(v*(T1*ev(W)*ev(D)).as_expr()-1)
gb=S.groebner(Z,g,q,v,domain=F,order='grevlex')
print('all s affine rows zero under guards:',[x.as_expr() for x in gb.polys],flush=True)
assert list(gb)==[1]
