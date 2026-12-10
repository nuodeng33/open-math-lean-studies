import sys,pickle
from sympy import symbols,expand,Poly,Matrix,cancel,factor,QQ,Rational
from sympy.polys.rings import ring
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z,shift=symbols('t Z Shift')
raw,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,lo=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
F,G=ys[2],ys[5]
which=sys.argv[1]
hf=(2*U/5 if which=='two' else 3*U/8)
late={v:0 for n,v in ys.items() if n not in (2,3,5)};late[K0]=0
H={n:expand(p.subs(late,simultaneous=True)) for n,p in raw.items()}
for n in (17,18,15):H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
lo={n:expand(p.subs(late,simultaneous=True)) for n,p in lo.items()}
Es=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],4*H[17]+H[15],lo[6]]
X=(K,V,t,I,J,L,R)
if which=='two':Es+=[lo[11]];X+=(q,)
res=[lo[5]-B*H[17],H[17],lo[11],lo[3]+5*B*H[17]]
coefbase=(A,B,U,F,G,Z,shift)
field=QQ.frac_field(*coefbase)
RR,a,b=ring('ep,fr',field)
s=3 if which=='two' else 1
DD=7*F*U-8*G
Dstar=RR(hf) + (b*b*RR(shift) if which=='two' else -(a/144+a*a*5/(144*A))*b*RR(DD/A))
base={P:a,F:b*RR(F),G:b*RR(G),Z:b*RR(Z),D:Dstar}
base.update({v:RR.zero for v in X});base[V]=3*RR(A)*Dstar-RR(A*U)
if which!='two': base[q]=-3*a**4/(2*B)
vrs=tuple(base)
loc={v:0 for v in vrs};loc[D]=hf;loc[V]=A*(3*hf-U)
M=Matrix([[cancel(row.diff(v).subs(loc,simultaneous=True)) for v in X] for row in Es]);M=M.inv(method='DM')
mi=[[field.from_sympy(M[i,j]) for j in range(len(X))] for i in range(len(X))]
compiled=[]
for pol in [*Es,*res]:
 compiled.append([(mm,field.from_sympy(cc)) for mm,cc in Poly(pol,*vrs).terms()])
def cap(z):return RR.from_dict({(i,j):c for (i,j),c in z.items() if i<=5 and j<=s})
def allpows(free):
 pp=[]
 for i,v in enumerate(vrs):
  n=max(m[i] for out in compiled for m,c in out)
  r=[RR.one]
  for k in range(n): r.append(cap(r[-1]*free[v]))
  pp.append(r)
 return pp
def evaluation(rows,pp):
 z=RR.zero
 for mm,c in rows:
  t=RR(c)
  for i,k in enumerate(mm):
   if k:t=cap(t*pp[i][k])
   if not t:break
  z+=t
 return z
print('MF758_SETUP',which,[len(x) for x in compiled],flush=True)
for i in range(6):
 for j in range(s+1):
  if i==j==0:continue
  probs=allpows(base)
  src=[evaluation(r,probs).get((i,j),field.zero) for r in compiled[:len(Es)]]
  moves=[-sum(a*b for a,b in zip(line,src)) for line in mi]
  for v,y in zip(X,moves):base[v]+=a**i*b**j*y
 print('MF758_FULL_LOW_SOLVED_GEOM',which,i,flush=True)
pp=allpows(base)
for name,r in zip(('C5','H17','L11','C'),compiled[-4:]):
 print('MF758_FULL_LOW_JETS',which,name,factor(evaluation(r,pp).as_expr()),flush=True)

if which=='two':
 cs=[evaluation(r,pp) for r in compiled[-4:]]
 for name,c in zip(('C5','H17','L11','C'),cs):
  for idx in sorted(c):
   i,j=idx
   if (3*i+j <= 15):
    print('MF767_WEIGHTED',name,i,j,factor(field.to_sympy(c[idx])),flush=True)
c5=evaluation(compiled[-4],pp)
take={mm:cc for mm,cc in c5.items() if 3*mm[0]+mm[1]<=15}
want={(4,2):-45*A**2*shift/2,
      (4,3):-5*A**2*shift*(31*F*U-8*G+3*U**2*Z)/(6*U),
      (5,0):29*A*U/4}
assert take=={mm:field.from_sympy(v) for mm,v in want.items()}
assert Rational(29,4)-Rational(45,2)/3==-Rational(1,4)
assert -Rational(1,4)+Rational(5,2)*(-Rational(73,12))==-Rational(371,24)
print('MF775_FULL_WEIGHTED_AND_TERMINAL_ARITHMETIC_OK',flush=True)
