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
def bilinear(row,u,v):
 s=0
 for i,a in enumerate(VS):
  for j,b in enumerate(VS):
   c=ev(row.diff(a,b))
   if c!=0 and u[i]!=0 and v[j]!=0:s+=c*u[i]*v[j]
 return factor(s)
h2=[bilinear(row.diff(W),dx,dx)/2 for row in allrows]
print('LOW11_SECOND_HIGH_W_SOURCES',h2,flush=True)
x2=[factor(a) for a in -Minv*Matrix(h2)]+[0,0]
print('LOW11_SECOND_W_FULL_JET',x2,flush=True)
co=bilinear(target,dx,x2)
print('LOW11_SHIFTED_CUBIC_W_EXACT',co,flush=True)
assert all(t==0 for t in h2)
assert all(t==0 for t in x2)
assert co==0
print('MF706_LOW11_CENTERED_THROUGH_GEOMETRY_CUBIC_ALL_W',flush=True)
basefree={F:0,G:0,D:3*U/8,K:U*P/4,J:U*R/8,V:U*A/8,L:0}
diff=early[3]-U*early[6]/8
assert cancel(diff.subs(basefree,simultaneous=True))==0
# Here D remains an arbitrary variable: both baselines used to compare the
# delta-shift vanish simultaneously at the absolute geometric origin.
origin={A:0,P:0,S:0,R:0,K:0,I:0,J:0,V:0,L:0}
assert all(cancel(z.subs(origin,simultaneous=True))==0 for z in (early[6],diff))
for row in allrows:
    assert cancel(row.subs(origin,simultaneous=True))==0
print('MF707_DIFF_EXACT_UNFORCED_AND_ABSOLUTE_GEOMETRY_BASE',flush=True)
