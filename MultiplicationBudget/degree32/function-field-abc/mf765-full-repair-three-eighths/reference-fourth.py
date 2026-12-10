import sys,pickle
from sympy import symbols,expand,Poly,Matrix,cancel,factor,QQ,Rational
from sympy.polys.rings import ring
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z,shift=symbols('t Z Shift')
raw,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,lo=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
F,G=ys[2],ys[5]
which=sys.argv[1]
assert which in ('linear','all')
hf=3*U/8
late={v:0 for n,v in ys.items() if n not in (2,3,5)};late[K0]=0
H={n:expand(p.subs(late,simultaneous=True)) for n,p in raw.items()}
for n in (17,18,15):H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
lo={n:expand(p.subs(late,simultaneous=True)) for n,p in lo.items()}
Es=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],4*H[17]+H[15],lo[6]]
X=(K,V,t,I,J,L,R)
res=[lo[5]-B*H[17],H[17],lo[11],lo[3]+5*B*H[17]]
Q=symbols("Q")
coefbase=(A,B,U,F,G,Z,shift,Q)
field=QQ.frac_field(*coefbase)
RR,a,b=ring('ep,fr',field)
s=1 if which=='linear' else 0
order=5 if which=='linear' else 4
DD=7*F*U-8*G
Dstar=RR(hf) - (a/144+a*a*5/(144*A))*RR(DD/A)*(b if s else RR.one)
base={P:a,D:Dstar}
if s: base.update({F:b*RR(F),G:b*RR(G),Z:b*RR(Z)})
base.update({v:RR.zero for v in X});base[V]=3*RR(A)*Dstar-RR(A*U)
base[q]=a**4*RR((Q if s else Rational(5,18))/B)
vrs=tuple(base)
loc={v:0 for v in vrs};loc[D]=hf;loc[V]=A*(3*hf-U)
M=Matrix([[cancel(row.diff(v).subs(loc,simultaneous=True)) for v in X] for row in Es]);M=M.inv(method='DM')
mi=[[field.from_sympy(M[i,j]) for j in range(len(X))] for i in range(len(X))]
compiled=[]
for pol in [*Es,*res]:
 compiled.append([(mm,field.from_sympy(cc)) for mm,cc in Poly(pol,*vrs).terms()])
def cap(z):return RR.from_dict({(i,j):c for (i,j),c in z.items() if i<=order and j<=s})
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
for i in range(order+1):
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

if s:
 c,l11 = [evaluation(r,pp) for r in (compiled[-1],compiled[-2])]
 assert c.get((5,1),field.zero) == field.from_sympy(A*(Q-3)*DD/12)
 assert l11.get((4,1),field.zero) == field.from_sympy((5-18*Q)*DD/216)
 assert all(i>=5 for i,j in c)
 print('MF762_LINEAR_H3_8_REFERENCE_IDENTITIES_OK')
else:
 c=evaluation(compiled[-1],pp)
 assert c == RR.zero
 print('MF762_ALL_FREEZE_AXIS_THROUGH_P4_OK')

if s:
 lam=base[L]
 coeff=lam.get((4,1),field.zero)
 print('MF764_LAMBDA_FOURTH',field.to_sympy(coeff),flush=True)
 assert coeff == field.from_sympy(20*DD/(27*A**3*U))
