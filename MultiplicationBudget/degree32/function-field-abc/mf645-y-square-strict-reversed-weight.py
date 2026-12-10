from pathlib import Path
from sympy import *
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
repo=Path(__file__).resolve().parent
qpath=repo/'outer-beta3-exact-high-weights.py'
exec(qpath.read_text().split('for n,expr in H.items():')[0])
y,A,L,P,K,I,J,V,R,B,G,U,Z,T=symbols('y A L P K I J V R B G U Z T')
Xs={d[2]:y*y*A,d[3]:y,d[4]:P,d[6]:y*y*L,d[7]:y*K,d[8]:R,d[9]:y**3*V,
 d[10]:y*y*I,d[11]:y*J,d[12]:B}
Ys={Y[j]:{2:y*y*U,3:y*Z,5:y**3*T}.get(j,0) for j in range(2,13)}
def normal(s,w):
 p=Poly(s,y)
 assert all((k-w)%4==0 and k>=w for (k,),c in p.terms())
 return expand(sum(c*G**((k-w)//4) for (k,),c in p.terms()))
normH=[normal(H[i].subs(d[5],D7exact).subs(Xs).subs(Ys),w)
 for i,w in [(23,3),(19,3),(17,1),(18,2),(15,3)]]
RR,*pvars=ring('y A L P K I J V R B U Z T',QQ)
yy,aa,ll,pp,kk,ii,jj,vv,rr,bb,uu,zz,tt=pvars
XR,x=ring('x',RR)
d5=yy**3*(tt-6*aa+3*uu+3*aa*zz-2*uu*zz)/3
c5=yy**3*(6*aa-2*aa*zz-2*uu+tt)-2*d5
den=x**12+yy**2*aa*x**10+yy*x**9+pp*x**8+d5*x**7+yy**2*ll*x**6+yy*kk*x**5+rr*x**4+yy**3*vv*x**3+yy**2*ii*x**2+yy*jj*x+bb
rem=(x**32+yy**2*uu*x**30+yy*zz*x**29+yy**3*tt*x**27).rem(den)
def cn(s,w):
 sy=(A,L,P,K,I,J,V,R,B,U,Z,T)
 assert all((k-w)%4==0 and k>=w for (k,*e),c in s.items())
 return expand(sum(Rational(str(c))*G**((k-w)//4)*prod(a**b for a,b in zip(sy,e)) for (k,*e),c in s.items() if k<=w+8))
normL=[cn(rem.get((i,),RR.zero)+c*rem.get((8,),RR.zero),w)
 for i,w,c in [(11,3,0),(7,3,0),(9,1,0),(10,2,0),(5,1,2*yy-yy*zz),(6,2,2*yy**2*aa-yy**2*uu),(3,3,-c5)]]
gg=Symbol('gg')
normL[2]=normL[2]-gg*normL.pop(3)
F=normH+normL

root={P:0,K:0,I:0,J:0,R:0,q:0,t:0,G:0,V:0}
root[V]=factor(-F[0].subs(root)/F[0].coeff(V).subs(root))
print('pure y leading recovered V',root[V],flush=True)
assert all(factor(f.subs(root))==0 for f in F)
print("pure baseline exact with all actual early parameters and tilt",flush=True)
root0={**root,A:0,L:0,U:0,Z:0,T:0,gg:0}
root0[V]=root[V].subs({A:0,L:0,U:0,Z:0,T:0})
xs=(P,K,U,Z,T,A,L,V,q,t,I,J,R)
dep=[V,q,t,I,J,R]
rows=[0,1,3,6,7,9]
D=Matrix([[factor(F[j].diff(u).subs(root)) for u in dep] for j in rows])
M=Matrix([[factor(f.diff(u).subs(root)) for u in dep] for f in F])
print('six-row determinant',factor(D.det().subs(gg,0)),flush=True)

targets=(2,4)
M2=M.extract(list(targets),list(range(len(dep))))
s0={A:0,L:0,U:0,Z:0,T:0,gg:0}
assert D.det().subs(s0)!=0
rowsX=list(range(len(dep)))
jmat=D.inv()
for a in (P,K):
 r=Matrix([factor(f.diff(a).subs(root)) for f in F])
 v=[factor(x) for x in r.extract(list(targets),[0])-M2*jmat*r.extract(rows,[0])]
 print("strict residual first jets",a,v,flush=True)
 assert v==[0,0]
r=Matrix([factor(f.diff(G).subs(root0)) for f in F])
D0=D.subs(s0)
M0=M2.subs(s0)
assert list(r.extract(list(targets),[0])-M0*D0.inv()*r.extract(rows,[0]))==[3,0]
print("tau source after exact elimination 3,0",flush=True)
p,k=symbols('p k')
Y=Matrix([[factor(f.diff(a).subs(root0)) for a in (P,K)] for f in F])
v1=Matrix.vstack(-D0.inv()*Y.extract(rows,[0,1])*Matrix([p,k]),Matrix([p,k]))
d=[expand((v1.T*hessian(F[i],dep+[P,K]).subs(root0)*v1)[0]/2) for i in rows]
c=[expand((v1.T*hessian(F[i],dep+[P,K]).subs(root0)*v1)[0]/2) for i in targets]
z=[factor(x) for x in Matrix(c)-M0*D0.inv()*Matrix(d)]
print("strict residual quadratic forms",z,flush=True)
assert z[0]==0 and expand(z[1]+2*(244*p*p+174*p*k+51*k*k)/15)==0
assert (174**2-4*244*51)==-19500
print("MF25_Y_SQUARE_STRICT_REVERSED_WEIGHT_645_OK",flush=True)
