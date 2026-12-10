import sys
from pathlib import Path
from sympy import cancel, factor, Poly
scope=Path(sys.argv[1])
te={}
exec((scope/'mf702-q-falls-W-tangent/tangent.py').read_text().split('for j,z in Y.items():',1)[0],te)
ell={}
exec((scope/'mf698-q-falls-generic/base.py').read_text().split('for n in (5,6,3,11,9):',1)[0],ell)
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=[te[k] for k in 'A R P K I J V D W S L K0 U B'.split()]
F,G,Z,D0=te['F'],te['G'],ell['Z'],te['D0']
iv=dict(zip([I,J],[cancel(a.subs({ell['F']:F,ell['G']:G,ell['H']:D0},simultaneous=True)) for a in ell['sol']]))
low=(scope/'mf698-q-falls-generic/low.py').read_text()
low=low.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf698-q-falls-generic/high.py')!r})").replace("if sum(e)-e[7]<=3","if e[-1]==0")
env={'__file__':str(scope/'mf698-q-falls-generic/high.py')}
exec(low,env)
early={n:val.subs(te['late'],simultaneous=True) for n,val in env['Out'].items()}
p0={A:0,P:0,S:0,K:0,V:0,L:0,D:D0,**iv}
p0[R]=0
p0[I]=p0[J]=0
ev=lambda x:cancel(x.subs(p0,simultaneous=True))
for n,row in [(11,early[11]),(7,early[7]),(10,early[10]-Z*early[9])]:
 print(n,'base',ev(row),'gradient',[(str(x),factor(ev(row.diff(x)))) for x in (A,K,V,L,I,J,P,S)],flush=True)
from sympy import Matrix, symbols
pdir,qdir=symbols('pdir qdir')
VS=(A,K,V,L,I,J,P,S)
hrows=[te['Y'][j] for j in (17,18,23,15)]
lrows=[early[7],early[10]-Z*early[9]]
allrows=hrows+lrows
target=early[11]-B*te['Y'][23]
assert not target.has(W)
assert all(ev(target.diff(t))==0 for t in VS)
# At I_g=0 the six-row Jacobian is independent of W.
M=Matrix([[ev(row.diff(t)).subs(W,0) for t in VS[:6]] for row in allrows])
assert all(not ev(row.diff(t)).has(W) for row in allrows for t in VS[:6])
Minv=M.inv(method='DM')
Q=Matrix([ev(row.diff(P))*pdir+ev(row.diff(S))*qdir for row in allrows])
dx=[factor(s) for s in -Minv*Q]+[pdir,qdir]
assert all(not u.has(W) for u in dx)
print('LOW11_FIRST_FULL_GEOMETRIC_JET',dx,flush=True)
from sympy import expand, Poly, sympify
eps=symbols('geom')
ec=symbols('freeze')
f0=te['D0']
def transform(poly,dx2=None):
 vals={t:eps*dt for t,dt in zip(VS,dx)}
 if dx2 is not None:
  vals={t:vals[t]+eps**2*dt for t,dt in zip(VS,dx2)}
 vals.update({D:f0,R:0})
 return poly.subs(vals,simultaneous=True).expand()
h20=[factor(transform(z.subs(W,0)).coeff(eps,2)) for z in allrows]
x2=[factor(a) for a in -Minv*Matrix(h20)]+[0,0]
print('UNIT_T_W0_GEOM2',x2,flush=True)
h3w=[factor(transform(z.diff(W),x2).coeff(eps,3)) for z in allrows]
print('UNIT_T_THIRD_W_SOURCES',h3w,flush=True)
x3w=[factor(a) for a in -Minv*Matrix(h3w)]
print('UNIT_T_THIRD_W_RECOVERY',x3w,flush=True)
for n,pol in [(6,early[6]),('diff',early[3]-U*early[6]/8)]:
    deriv=[ev(pol.diff(t)) for t in VS[:6]]
    ans=cancel(sum(a*b for a,b in zip(deriv,x3w)))
    N,Dn=ans.as_numer_denom()
    if n==6:
        ans=cancel(ans.subs({F:0,G:0,Z:0},simultaneous=True))
    else:
        assert N.subs({F:0,G:0,Z:0},simultaneous=True)==0
        ans=cancel(N.subs({F:ec*F,G:ec*G,Z:ec*Z},simultaneous=True).expand().coeff(ec,1)/Dn.subs({F:0,G:0,Z:0},simultaneous=True))
    print('UNIT_T_LOW_CUBIC_W',n,factor(ans),flush=True)
    assert ans==0
# Exact D,P,q mixed early jet for the critical equality, with no freeze sources.
# R-direction may be as early as P when the cubic low6 is read.
rdir=symbols('rdir')
s0={F:0,G:0,Z:0,R:0,D:3*U/8}
pv={A:0,P:0,S:0,R:0,K:0,I:0,J:0,V:0,L:0}
def origin(q):
    return cancel(q.subs(pv,simultaneous=True).subs(s0,simultaneous=True))
VSd=(*VS,R)
N0=Matrix([[origin(row.diff(t)) for t in VS[:6]] for row in allrows])
Q0=Matrix([origin(row.diff(P))*pdir+origin(row.diff(S))*qdir+origin(row.diff(R))*rdir for row in allrows])
dx0=[factor(v) for v in -N0.inv(method='DM')*Q0]+[pdir,qdir,rdir]
assert all(origin(row.diff(D))==0 for row in allrows)
QR=Matrix([sum(origin(row.diff(D,t))*dt for t,dt in zip(VSd,dx0)) for row in allrows])
mixed=list(map(factor,-N0.inv(method='DM')*QR))
r=early[3]-U*early[6]/8
m0=factor(sum(origin(r.diff(t))*dv for t,dv in zip(VS[:6],mixed))+sum(origin(r.diff(D,t))*dv for t,dv in zip(VSd,dx0)))
print('D_AND_GEOMETRY_MIXED_DIFF',m0,flush=True)
assert m0==0
from sympy import Rational
unitC=5*pdir**3-15*pdir**2*qdir+20*pdir*qdir**2-8*qdir**3
lt=cancel(x3w[3])
ln,ld=lt.as_numer_denom()
lc=cancel(ln.subs({F:ec*F,G:ec*G,Z:ec*Z},simultaneous=True).expand().coeff(ec,1)/ld.subs({F:0,G:0,Z:0},simultaneous=True))
assert cancel(lc-Rational(4,75)*(7*F*U-8*G)*unitC/U)==0
print('MF709_UNIT_T_RESONANT_LOW_SOURCES_VERIFIED',flush=True)
