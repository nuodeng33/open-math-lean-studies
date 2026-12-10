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
s=1
DD=7*F*U-8*G
Dstar=RR(hf) + b*RR(shift)
base={P:a,D:Dstar}
base.update({v:RR.zero for v in X});base[V]=3*RR(A)*Dstar-RR(A*U)
vrs=tuple(base)
loc={v:0 for v in vrs};loc[D]=hf;loc[V]=A*(3*hf-U)
M=Matrix([[cancel(row.diff(v).subs(loc,simultaneous=True)) for v in X] for row in Es]);M=M.inv(method='DM')
mi=[[field.from_sympy(M[i,j]) for j in range(len(X))] for i in range(len(X))]
compiled=[]
for pol in [*Es,*res]:
 compiled.append([(mm,field.from_sympy(cc)) for mm,cc in Poly(pol,*vrs).terms()])
def cap(z):return RR.from_dict({(i,j):c for (i,j),c in z.items() if i<=3 and j<=s and i+j<=3})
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
for i in range(4):
 for j in range(s+1):
  if i==j==0 or i+j>3:continue
  probs=allpows(base)
  src=[evaluation(r,probs).get((i,j),field.zero) for r in compiled[:len(Es)]]
  moves=[-sum(a*b for a,b in zip(line,src)) for line in mi]
  for v,y in zip(X,moves):base[v]+=a**i*b**j*y
 print('MF758_FULL_LOW_SOLVED_GEOM',which,i,flush=True)
pp=allpows(base)

z=evaluation(compiled[-1],pp)
print('MF773_C2_ZERO_OR_NOT',z.get((2,0),field.zero)==field.zero,flush=True)
print('MF773_C2_DERIV_ZERO_OR_NOT',z.get((2,1),field.zero)==field.zero,flush=True)
print('MF773_C3_ZERO_OR_NOT',z.get((3,0),field.zero)==field.zero,flush=True)
assert z==RR.zero
print('MF773_FULL_H25_C_LOW_IDEAL_OK',flush=True)
