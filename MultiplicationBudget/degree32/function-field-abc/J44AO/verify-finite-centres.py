"""J44AO. Excludes a uniform finite-centre argument on an open A-index-zero cell.
Requires python-flint. --cross replays upstream A signs and C gate values.
"""
import sys
if not __debug__:raise RuntimeError("assertions required")
from flint import fmpq_poly as P, fmpq as Q, fmpq_mpoly_ctx as MPC, fmpq_mat as Mat
X=P([0,1])
def res(F,G):
 return (F % G)[G.degree()-1]/G[G.degree()]
def hsolve(Y,A,B):
 k=(Y[30]-3*A)/2; l=(Y[29]-3*B)/2
 z=(5*A*B-A*Y[29]-B*Y[30])/2+Y[27]/3-Y[30]*Y[29]/6
 H=X**8+A*X**6+B*X**5+z*X**3; L=X**4+k*X**2+l*X
 h=z-A*l-B*k+2*k*l
 if not h:return h,0,0,0
 a=res(Y,(H*L)**2)/(2*h)
 for j in (4,2,1):
  H+=(Y-H**3*(L+a)**2)[24+j]/3*X**j
 return h,H,L,a

def numer(Y,A,B):
 h,H,L,a=hsolve(Y,A,B)
 assert h
 Z=X**4+(A-L[2])*X**2+(B-L[1])*X
 H0=H+2*a/3*Z
 return res(Y,H**2)*h**2,res(Y,H)*h**5,a*h,h,res(Y,H0**2*L)
R=MPC.get(['A','B']);A,B=R.gens()
def ip(Y):
 x=[Q(j) for j in range(21,38)]
 M=Mat([[u**j for j in range(17)] for u in x]).inv()
 vals=[[numer(Y,u,v) for v in x] for u in x]
 def poly(k):
  C=M*Mat([[t[k] for t in row] for row in vals])*M.transpose()
  return R.from_dict({(i,j):C[i,j] for i in range(17) for j in range(17) if C[i,j]})
 F,G,N,h,R0=map(poly,range(5))
 assert all(2*i+3*j<=13 for i,j in R0.monoms())
 assert F.degrees()==(9,9) and G.degrees()==(16,16)
 assert N.degrees()==(3,3) and h.degrees()==(1,1)
 assert all(2*i+3*j<=27 for i,j in F.monoms())
 assert all(2*i+3*j<=50 for i,j in G.monoms())
 for i in range(1,5):
  tx,ty=Q(i,7),Q(-i,9)
  assert numer(Y,tx,ty)==tuple(f(tx,ty) for f in (F,G,N,h,R0))
 return F,G,N,h,R0
sample=[-1,1,1,-1,-3,-1,-1,8,3,1,-3,-3,-1,-3,-1,3,3,-3,2,-3,-2,-1,3,-2,-2,-3,1,-3]
Y=(X**16+P(sample[:15]))**2+X**3*P(sample[15:])

F,G,N,h,R0=ip(Y)
def unt(M,idx):
 a=P()
 for ij,k in M.to_dict().items():
  assert ij[1-idx]==0
  a[ij[idx]]=k
 return a
def lc(M,j):
 p=P(); v=M.degrees()[j]
 for ij,k in M.to_dict().items():
  if ij[j]==v:p[ij[1-j]]=k
 return p
assert lc(F,1).degree()==0 and lc(F,0).degree()==3
from flint import ctx,arb,arb_poly,arb_mat
ctx.prec=256
def reals(j):
 T=unt(F.resultant(G,j),1-j)
 V=unt(h.resultant(N,j),1-j)
 assert T.degree()==198 and V.degree()==6
 assert V.gcd(V.derivative()).degree()==0 and V.gcd(lc(h,j)).degree()==0
 assert V.gcd(lc(F,j)).degree()==0
 assert V.gcd(unt(h.resultant(R0,j),1-j)).degree()==0
 W,rem=divmod(T,V**10)
 assert not rem and W.degree()==138
 assert W.gcd(V).degree()==0 and W.gcd(W.derivative()).degree()==0
 roots=W.complex_roots()
 assert len(roots)==138 and all(e==1 and (x.imag==0 or 0 not in x.imag) for x,e in roots)
 rr=[x.real for x,e in roots if x.imag==0]
 assert len(rr)==14
 print('eliminate',j,'resultant degree 198 = 6*10 + 138 (squarefree); 14 simple real projections')
 return rr
ra,rb=reals(1),reals(0)
def val(f,a,b):return sum(arb(c)*a**i*b**j for (i,j),c in f.to_dict().items())
pairs=[(i,j) for i,a in enumerate(ra) for j,b in enumerate(rb) if 0 in val(F,a,b) and 0 in val(G,a,b)]
assert len(pairs)==14
assert all(sorted(p[k] for p in pairs)==list(range(14)) for k in (0,1))
assert all(0 not in val(h,ra[i],rb[j]) for i,j in pairs)
X=arb_poly([0,1]); YY=arb_poly(list(Y))
def jt(Y,D,M,N,L,t):
 # Differentiate unreduced eleven equations at frozen Y.
 A,B=D[6],D[5];x,y=Y[30]/2,Y[29]/2;q=N[8]
 U=Y//D-M*M+N*N+t*L*L
 assert all(0 in (M%D)[j] for j in (6,5,3))
 assert all(0 in U[j] for j in (11,10,9,7))
 assert 0 in (Y%D)[7]
 assert all(0 in (U%D)[j] for j in (6,5,3))
 T=[]
 for i in range(11):
  e=[arb(int(j==i)) for j in range(11)]
  da,db=e[6],e[7]
  dc=(arb(5)/2*B-y)*da+(arb(5)/2*A-x)*db
  dL=-arb(3)/2*(da*X**2+db*X)
  dD=e[0]*X**4+e[1]*X**2+e[2]*X+da*X**6+db*X**5+dc*X**3+e[8]
  dN=q*dD+e[3]*D+e[4]*X**2+e[5]*X+e[9]*X**4
  dQ=(-Y*dD)//(D**2)
  dM=(dQ+2*N*dN)//(2*M)
  dU=dQ-2*M*dM+2*N*dN+e[10]*L**2+2*t*L*dL
  dr=(dM-(M//D)*dD)%D
  dI=(-(Y//D)*dD)%D
  dpi=dU-U[8]*dD-dU[8]*D
  T.append([dr[j] for j in (6,5,3)]+[dU[j] for j in (11,10,9,7)]+[dI[7]]+[dpi[j] for j in (6,5,3)])
 return arb_mat(T).det()

def ctr(Y,A,B):
 h,H,L,c=hsolve(Y,A,B)
 K=-res(Y-H**3*(L+c)**2,H*H*L)/h
 if K<0:return K,None
 assert K>0
 U=Y//H+K*H**2
 M=X**12
 for i in range(11,-1,-1):M+=(U-M*M)[12+i]/2*X**i
 T=M-H*(L+c);R=U-M*M
 S=-(R[10]*X**2+R[9]*X)*arb("0.5")
 U0=R+2*H*S+S*S*(1/K)
 Z=U0-res(U0,L)/h*H
 V=Z[8]*X**4+(Z[6]-L[2]*Z[8])*X**2+(Z[5]-L[1]*Z[8])*X
 def perp(z):return z[2]-L[2]*z[4],z[1]-L[1]*z[4]
 u,v=perp(-T);s,t=perp(2/K*S);a,b=perp(-V)
 lam=u*t-v*s
 C=(a*t-b*s)/lam;mu=(b*u-a*v)/lam
 alpha=V[4]-C*T[4]+3*C*C/4+mu*mu/K
 J=val(F.derivative(0),A,B)*val(G.derivative(1),A,B)-val(F.derivative(1),A,B)*val(G.derivative(0),A,B)
 sig=-J*lam # h^3*h^(2+5) even
 assert (alpha>0 or alpha<0) and 0 not in sig
 predicted=-27*K**2*J*lam/(h**4)
 for q in (K.sqrt(),-K.sqrt()):
  D=H+C
  Mfin=M-C/2*(L+c)+mu
  N=q*D+(mu*L+S)*(1/q)
  raw=jt(Y,D,Mfin,N,L,-alpha)
  assert 0 not in raw and 0 in raw-predicted
 return K,(alpha,1 if sig>0 else -1)

seen=set()
for i,j in pairs:
 a,b=ra[i],rb[j]
 k,c=ctr(YY,a,b)
 if c:
  alpha,sg=c
  if sg==1:assert 1<a and a<arb("1.2") and 17<k and k<18 and 4716<alpha and alpha<4717
  else:assert arb("1.4")<a and a<arb("1.5") and 7<k and k<8 and 8185<alpha and alpha<8186
  assert sg not in seen
  seen.add(sg)
assert seen=={-1,1}
print('14 matches away from h=0; K<0: 12, K>0: 2, both alpha>0, opposite local indices.')

# Reuse the J36 ordered C map and weighted contraction bound (no external scripts).
tags=[i for i in range(31) if i not in (0,1,2,4)]
CT=MPC
def cmap():
    ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
    s=ctx.gens()
    X=s[27]
    A,B,c4,chi,c2,c1,c0,d,f=s[:9]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=s[17:21]
    U=q*C+u4*X**4+u2*X**2+u1*X
    V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
    Y=C*(M*M-U*U+s[21]*C+V)+s[26]*M
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    rx=CT.get(['s'+str(i) for i in range(27)],ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    return [coeff(Y,i) for i in tags],[coeff(g) for g in (hp,q,B)]

def grid(x,p=10**27):
    return Q(x.p*p//x.q,p)
def lip(f,v,r,k,w):
    # absolute-coefficient majorant differentiated at |v|+r*w.
    a=[abs(x)+r*y for x,y in zip(v,w)]
    b=Q(0)
    for m,c in f.to_dict().items():
        z,d,d2=abs(c),0,0
        for x,y,ex in zip(a,w,m):
            for _ in range(ex):
                z,d,d2=z*x,x*d+y*z,x*d2+2*y*d
        b+=d if k==1 else d2
    return b
def check(target,seed,delta):
    def lin(v):
        D=Mat([[d(*v) for d in row] for row in J])
        f=Mat([[g(*v)-t] for g,t in zip(F,target)])
        return D,f
    v=[Q(t,10**11) for t in seed]
    D,f=lin(v)
    for _ in range(3):
        step=D.solve(f)
        v=[grid(t-step[j,0],10**48) for j,t in enumerate(v)]
        D,f=lin(v)
    D,f=lin(v)
    B=D.inv()
    rows=B.tolist()
    b=B*f
    w=[max(Q(1,1000),sum(map(abs,u))) for u in rows]
    w=[Q((z*10**6).p//(z*10**6).q+1,10**6) for z in w]
    r=2*delta
    h0=[lip(g,v,r,2,w) for g in F]
    H=max(sum(abs(e)*b0 for e,b0 in zip(row,h0))/w0 for row,w0 in zip(rows,w))
    err=max(abs(b[i,0])/w[i] for i in range(27))
    margin=min(abs(g(*v))/lip(g,v,r,1,w) for g in guards)
    assert err<delta/100 and r*H<Q(49,100)
    assert margin>r
    assert all(sum(map(abs,u))<=wi for u,wi in zip(rows,w))
    return r*H,err,margin,v,D,w


seed=[76755029074,-9057973814,838608636,3825987321,44564632958,-12903782890,25753486941,
      -138377514537,-295471013092,-39949285450,-332505454547,166311520290,460278219228,
      766519285890,-286679731027,-278449350191,-27123884232,22108846427,16871592524,
      -96703158215,-297873780614,420084004946,87226745279,-360800873402,-211136507528,
      -225036905161,71558617069]
F,guards=cmap()
J=[[g.derivative(i) for i in range(27)] for g in F]
rH,err,margin,v,D,w=check([Y[i] for i in tags],seed,Q(1,10**17))
assert rH<Q(5,10**12) and margin>Q(1,1000) and D.det()
print('actual same-target C inverse, regular, h*q*B nonzero; rH<5e-12, guard margin>1/1000')
if '--cross' in sys.argv:
 import a_index_zero as azi,tail_signs as ts
 assert azi.sample==sample
 pt=azi.buildpt(dict(enumerate(sample,7)))
 wanted=[-1,5,4,0,-1,0,-1,-4,-1]
 assert azi.total(pt)==(0,wanted) and azi.intervals(pt)==wanted
 for y in [v]+[[a+(i==k)*j for i,a in enumerate(v)] for k in range(27) for j in (1,-1,2,-2,3,-3)]:
  out=ts.output(y+[Q(0)]*4,-1)
  assert [g(*y) for g in F]==[out[i] for i in tags]
 print('fixed upstream A zero-cell terms checked twice; original C matches the 27 seven-node stencils')
