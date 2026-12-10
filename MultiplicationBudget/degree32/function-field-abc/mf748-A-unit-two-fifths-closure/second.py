from pathlib import Path
from sympy import symbols,Matrix,expand,cancel,factor,Poly
from sympy import QQ
from sympy.polys.rings import ring
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
raw,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
F,G=ys[2],ys[5]
source=(scope/'mf698-q-falls-generic/low.py').read_text().replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf698-q-falls-generic/high.py')!r})")
source=source.replace('if sum(e)-e[7]<=3','if sum(e)-e[7]-e[0]-e[6]<=3')
data={'__file__':str(scope/'mf698-q-falls-generic/high.py')}
exec(source,data)
lo=data['Out']; H={**raw}
for n in (17,18,15):H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
unk=(K,V,t,I,J,L,R,q)
ls=tuple(ys[n] for n in (4,6,7,9))+(K0,)
origin={D:2*U/5,P:0,K:0,V:A*U/5,t:0,I:0,J:0,L:0,R:0,q:0,K0:0,F:0,G:0,Z:0,**{v:0 for n,v in ys.items() if n not in (2,3,5)}}
at=lambda p:expand(p.subs(origin,simultaneous=True))
rows=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],4*H[17]+H[15],lo[6],lo[11]]
C=lo[5]-B*H[17]
M=Matrix([[at(r.diff(v)) for v in unk] for r in rows]); mi=M.inv(method='DM')
field=QQ.frac_field(A,B,U,F,G,Z,*ls)
rings,ep,fr,lt=ring('ep,fr,lt',field)
Ep,Fr,Lt=symbols('ep fr lt')
us=symbols('s0:8')
sub={**origin,P:Ep,F:Fr*F,G:Fr*G,Z:Fr*Z}
sub.update({x:Lt*x for x in ls})
sub.update({x:origin[x]+s for x,s in zip(unk,us)})
ps=[]
for r in [*rows,C]:
 p=Poly(expand(r.subs(sub,simultaneous=True)),*us,Ep,Fr,Lt)
 ps.append([(mo,field.from_sympy(c)) for mo,c in p.terms() if mo[-3]<=2 and mo[-2]<=1 and mo[-1]<=1])
def trunc(p):return rings.from_dict({(i,j,k):c for (i,j,k),c in p.items() if i<=2 and j<=1 and k<=1})
ss=[rings.zero for u in unk]
def ev(poly):
 out=rings.zero
 for mon,c in poly:
  g=ep**mon[-3]*fr**mon[-2]*lt**mon[-1]*c
  for i,a in enumerate(mon[:-3]):
   if a:g=trunc(g*ss[i]**a)
   if not g:break
  out+=g
 return trunc(out)
mi0=[[field.from_sympy(mi[i,j]) for j in range(len(unk))] for i in range(len(unk))]
for n in range(3):
 for f in range(2):
  for y in range(2):
   if n==f==y==0: continue
   rr=[ev(p).get((n,f,y),field.zero) for p in ps[:-1]]
   vals=[-sum(c*z for c,z in zip(line,rr)) for line in mi0]
   for i,k in enumerate(vals):ss[i]+=ep**n*fr**f*lt**y*k
res=ev(ps[-1]);print('MF743_C5_SECOND_P_WITH_LATE',factor(res.as_expr()),flush=True)
base=qd=ls[3]
wanted=B*base*Ep**2*Lt*(40*F*U*Fr-5*G*Fr+6*U**2*Z*Fr+75*U)/(30*U)
assert cancel(res.as_expr()-wanted)==0
assert cancel(99*A*U/20+(5*B/2)*(189*A*U/(20*B))-1143*A*U/40)==0
print('MF748_QUINTIC_AND_LATE_COMBINATION_NONZERO',flush=True)
