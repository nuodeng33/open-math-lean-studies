"""MF25 J44AD. Ordered B: vertical boundaries cannot come from infinity."""
import itertools as it, sys
import sympy as s
from flint import fmpq as QQ, fmpq_mpoly_ctx as CT, nmod_mat as MM
if not __debug__: raise RuntimeError("enable assertions")
def unit(eq,*vs):
    g0=s.groebner([s.expand(e) for e in eq],*vs,domain=s.QQ,order="grevlex")
    assert list(g0)==[1],g0
def minors(m,n=None):
    n=n or m.cols
    return [m[list(I),list(J)].det().expand() for I in it.combinations(range(m.rows),n)
            for J in it.combinations(range(m.cols),n)]
x,a,b,d,f,g,r,c,t,y,v=s.symbols('X a b d f g r c t y v')
T=x**12+a*x**10+b*x**9+d*x**8+f*x**6+g*x**5+r*x**4
Y=x**32
def div(p,q):
 return tuple(s.expand(t) for t in s.div(p,q,x))
Q,R=div(Y,T);V,P=div(Q,T);W,L=div(T,V)
def cf(p,j):return s.expand(p).coeff(x,j)
def pi(p,j):return cf(p,j)-cf(p,8)*cf(V,j)
def hh(v):return s.expand(cf(v,3)-cf(W,2)*cf(v,5)-cf(W,1)*cf(v,6))
def e(j):return s.expand(pi(R,j)-c*pi(P,j))
def sub(w,sy):return s.factor(s.expand(w.subs(sy)))
for sub0,res in [({a:0,b:1},-6*(f+6)*(3*f-2)),({a:1,b:0},-18*g**2)]:
    assert not sub(hh(V),sub0)
    assert s.expand(sub(cf(P,11)*hh(L),sub0)-res)==0
cs=[({a:0,b:1,f:f0},(c,d,g,r)) for f0 in (s.Rational(2,3),-6)]+[({a:0,b:0,g:1},(c,d,f,r))]
for v0,vs_ in cs:
  for infinity in (0,1):
    forms=[s.expand((e(j) if not infinity else pi(P,j)).subs(v0)) for j in (11,10,9,7,6,5,3)]
    unit(forms,*vs_[infinity:])
print("I physical odd: 6/6 unit ideals over QQ",flush=True)
T=x**12+a*x**10+d*x**8+f*x**6+r*x**4
T1=b*x**9+a*(y-2*b)*x**7+g*x**5-v*f*x**3-v*r*x
Y=x**32;Y1=y*x**29
Q,R=div(Y,T);V,P=div(Q,T);W,L=div(T,V)
Q1,R1=div(Y1-Q*T1,T);V1,P1=div(Q1-V*T1,T);W1,L1=div(T1-V1*W,V)
def delta(p,p1,j):return cf(p1,j)-cf(p,8)*cf(V1,j)
A=cf(V,6);B=cf(V1,5);k=cf(W,2);l=cf(W1,1)
h=s.expand(cf(V1,3)-A*l-B*k+2*k*l)
H=s.expand(cf(L1,3)-k*cf(L1,5)-l*cf(L,6))
oddtest=s.expand(cf(P1,11)*H-h*((cf(V,4)-A*A)*cf(P1,11)+B*cf(P,10)+A*cf(P1,9)-cf(P1,7)))
def od(j):return s.expand(delta(R,R1,j)-c*delta(P,P1,j))
U=x**4+(A-k)*x**2; K=V-W*U
al,be=s.symbols('al be')
c8=V-al*U-be
Qbar=T+al*c8-al*K+2*al**2*U+be*W+(cf(P,10)+al*cf(L,6))*x**2
Wbig=Q-c*V+(T+c)*c8
def p6eq():
 return pi(P+al*U*L-al**2*U*K+al**3*U**2-(V-al*U)*(cf(P,10)+al*cf(L,6))*x**2+be*L,6)
def inf(p0):return s.expand(p0).coeff(c)
def num(p0):return s.cancel(p0).as_numer_denom()[0].expand()
av=s.solve(cf(c8,2).subs(a,1),al)[0]
bv=s.solve(cf(Qbar,2).subs(a,1).subs(al,av),be)[0]
assert not any(s.denom(s.cancel(q)).free_symbols for q in [av,bv])
q2=cf(Q-c*V,2)
E0=[e(10),e(6),q2]
O0=[od(i) for i in (11,9,7,5,3)]
eq1=[num(q.subs(a,1).subs({be:bv,al:av})) for q in [*E0,cf(Wbig,0),p6eq()]]
unit(eq1,c,r,f,d)
ja=s.Matrix([q.subs({a:1,v:5*b-2*y}) for q in O0]).jacobian([y,b,g])
unit([inf(e(10).subs(a,1)),inf(e(6).subs(a,1)),*minors(ja.applyfunc(inf))],r,f,d)
ss=[q.subs({a:1,c:0}) for q in E0]
g0=s.groebner(ss,r,f,d,order="grevlex",domain=s.QQ)
unit(ss+[g0.reduce(ja[:3,:].subs(c,0).det().expand())[1]],r,f,d)
assert s.expand(oddtest.subs(a,0)+2*f**2*(-3*b-v+y)**2)==0
dd={a:0,d:1,v:y-3*b}
unit([s.cancel(q.subs(dd)/f) for q in E0]+[s.Matrix([q.subs(dd) for q in O0[:3]]).jacobian([y,b,g]).det()],c,f,r)
assert s.expand(inf(e(10)).subs(dd))==-6*f
dd={a:0,d:0,f:1}
assert s.expand(e(10).subs(dd))==-3*r**2
dd[r]=0
assert s.expand(q2.subs(dd))==2*c-1
assert cf(c8,2).subs(dd)==-2 and s.expand(cf(Qbar+al*c8,2).subs(dd))==al
print("II even with a or f: 4 unit ideals and final X^2 pair",flush=True)

M,N,p,u,m8,al,be=s.symbols('M N p u m8 al be')
AA=M-2*a;BB=N-2*b;J=(2*p-M*N)/6
chi=J+(5*AA*BB-AA*N-BB*M)/2
tau=J-AA*BB/2
sigma=-d*m8-f*v-g*u
T=x**12+d*x**8+r*x**4
T2=a*x**10+f*x**6-r*u*x**2
T1=b*x**9+g*x**5-r*v*x
T3=tau*x**7+sigma*x**3
Y=x**32;Y1=N*x**29;Y2=M*x**30;Y3=p*x**27
def divv(A,B):
    a0,a1,a2,a3=A; b0,b1,b2,b3=B
    q,r=div(a0,b0)
    q1,r1=div(a1-q*b1,b0);q2,r2=div(a2-q*b2,b0)
    q3,r3=div(a3-q1*b2-q2*b1-q*b3,b0)
    return (q,q1,q2,q3),(r,r1,r2,r3)
Q0,R0=divv([Y,Y1,Y2,Y3],[T,T1,T2,T3]);V0,P0=divv(Q0,[T,T1,T2,T3]);W0,L0=divv([T,T1,T2,T3],V0)
Q,Q1,Q2,Q3=Q0;R,R1,R2,R3=R0;V,V1,V2,V3=V0;P,P1,P2,P3=P0;W,W1,W2,W3=W0;L,L1,L2,L3=L0
k=cf(W2,2);l=cf(W1,1);h=chi-AA*l-BB*k+2*k*l
def mix(j):return s.expand(cf(R3,j)-c*cf(P3,j)-(cf(R,8)-c*cf(P,8))*cf(V3,j))
def even(j):return s.expand(cf(R2,j)-c*cf(P2,j)-(cf(R,8)-c*cf(P,8))*cf(V2,j))
def odd(j):return s.expand(cf(R1,j)-c*cf(P1,j)-(cf(R,8)-c*cf(P,8))*cf(V1,j))
eq8=m8+AA*v+BB*u+chi
ev=[even(10),even(6),cf(Q2-c*V2,2)+u*cf(Q-c*V,4)]
ow=[odd(9),odd(5),cf(Q1-c*V1,1)+v*cf(Q-c*V,4)]
U=x**4
D0=V-al*U-be
qu=T+al*D0-al*(V-U*W)+2*al**2*U+be*W
def last(q,tt,vv,ww,uu,pp,ll,ml):
    dq=vv-al*uu
    qt=tt+al*dq-al*(vv-uu*W-U*ww)+2*al**2*uu+be*ww+(cf(pp,8+q)+al*cf(ll,4+q))*x**q
    return [cf(dq,q)+ml*cf(D0,4),cf(qt,q)+ml*cf(qu,4)]
ev+=last(2,T2,V2,W2,(AA-k)*x**2,P2,L2,u)
ow+=last(1,T1,V1,W1,(BB-l)*x,P1,L1,v)
assert not any(s.expand(oi-ei.subs({a:b,f:g,u:v,M:N})) for ei,oi in zip(ev,ow))
Lmat=s.Matrix(ev).jacobian([a,f,u,M])
assert not any(s.expand(z) for z in Lmat*s.Matrix([3,2*d,-1,8]))
assert s.expand(cf(Q,0)+d*(d**2-r)*(d**2-3*r))==0
extra=s.Matrix([[5,0,-1]])
def provebound():
    L0=Lmat[:,:3].subs(d,1)
    vec=s.Matrix([1,t,0])
    unit(list(L0[:3,1]),c,r)
    unit(list(L0[:3,:].subs(c,0)*vec),t,r)
    unit(list(L0*vec)+[c*be+(1-r)*(1-3*r)],al,be,t,c,r)
    assert extra*vec==s.Matrix([5])
    unit(minors(L0[:3,:2].applyfunc(inf)),r)
    unit(minors(L0[:3,:],2),c,r)
    for du,ru in [(0,1),(1,0)]:
        L1m=Lmat[:,:3].subs({d:du,r:ru})
        be0=-du*(du**2-ru)*(du**2-3*ru)
        for mm,xx,dd in [(L1m,[al,be,c],[c*be-be0]),(L1m[:3,:].col_join(extra),[c],[])]:
            unit(minors(mm[:,:2])+dd,*xx)
            unit(minors(mm)+dd+([t*(2*c+1)-1] if du else []),*xx,t)
        assert L1m[:3,:].subs(c,0).det()!=0
        if not du:
            assert L1m[:3,:].applyfunc(inf).nullspace()==[s.Matrix([-s.Rational(1,3),0,1])]
        else:
            assert L1m[:3,:].applyfunc(inf).det()!=0
            assert L1m[:3,:].subs(c,-s.Rational(1,2)).nullspace()==[s.Matrix([0,0,1])]
provebound()
print("IIIa ordinary even/odd scale bounds, including c=0 and infinity",flush=True)
S,Tt,ww=s.symbols("S Tt ww")
def mixcheck():
    LA=Lmat[:3,:3].subs(d,1)
    Eqs=[eq8.subs(m8,2*u*v)]+[mix(i).subs(m8,2*u*v) for i in [11,7,3]]
    def matrices(vec):
        q1,q2,q3=vec
        ch={a:3*M/8+q1*S,b:3*N/8+q1*Tt,f:M/4+q2*S,g:N/4+q2*Tt,
            u:-M/8+q3*S,v:-N/8+q3*Tt,p:7*M*N/8+ww/8,d:1}
        m=list(LA*s.Matrix(vec))
        row=[]
        for e0,cr in zip(Eqs,[0,0,m[0]/4,m[1]/8]):
           yy0=s.expand(e0.subs(ch))
           h0=yy0.coeff(ww); h1=yy0.coeff(S).coeff(Tt)
           assert s.expand(yy0-h0*ww-h1*S*Tt-cr*(M*Tt+N*S))==0
           row.append((h0,h1))
        assert row[0][0]==s.Rational(1,24)
        return m+[s.expand(h1-24*h0*row[0][1]) for h0,h1 in row[1:]]
    zk=s.Symbol("zk")
    for vec in [(1,t,y),(0,1,y),(0,0,1)]:
        eq=matrices(vec)
        unit(eq+[zk*r-1],zk,y,t,c,r)
        unit([inf(q) for q in eq],y,t,r)
    z0={a:3*M/8,b:3*N/8,f:M/4,g:N/4,p:7*M*N/8+ww/8,d:1,r:0}
    le=[s.factor(mix(i).subs(m8,m8-eq8).subs(z0)) for i in [11,7,3]]
    assert not any(ee.free_symbols-{ww,c} for ee in le)
    unit([s.cancel(ee/ww) for ee in le],c)
    assert any(inf(ee) for ee in le)
mixcheck()
print("IIIb mixed orders: three projective kernel charts and r=0 excluded",flush=True)


vs="a b M N p z f g t al be u v r F G p11 p10 p9 de".split()+["y"+str(j) for j in range(3,29) if j not in (4,27)]+["x"]
ctx=CT.get(vs,ordering="lex")
gs=ctx.gens()
a,b,M,N,p,z,f,g,t,al,be,u,v,r=gs[:14]
x=gs[-1];y={j:gs[vs.index('y'+str(j))] for j in range(3,29) if j not in (4,27)}
A=M-2*a;B=N-2*b;k=3*a-M;l=3*b-N
J=(2*p-M*N)/6
chi=J+(5*A*B-A*N-B*M)/2
T=x**12+a*x**10+b*x**9+z*x**8+(J-A*B/2)*x**7+f*x**6+g*x**5+t*x**4+r*x**3+(k*t+u)*x**2+(l*t+v)*x
Y=x**32+M*x**30+N*x**29+p*x**27+sum(w*x**j for j,w in y.items())
def cf(P,var,n):
    j=vs.index(var)
    return ctx.from_dict({ee[:j]+(0,)+ee[j+1:]:zz for ee,zz in P.to_dict().items() if ee[j]==n})
def cv(P,n):
    return [cf(P,'x',i) for i in range(n+1)]
def div(P,Q):
    P=P.copy()
    G=[0]*(len(P)-len(Q)+1)
    for j in range(len(G)-1,-1,-1):
        G[j]=P[j+len(Q)-1]
        for i,q in enumerate(Q[:-1]):
            if q:P[j+i]-=G[j]*q
    return G,P[:len(Q)-1]
Tp=cv(T,12);Yp=cv(Y,32)
Q,R=div(Yp,Tp);V,P=div(Q,Tp);W,L=div(Tp,V)
def qij(pp,j):return pp[j]-(V[j]*pp[8] if j<8 else 0)
D=V.copy();D[4]-=al;D[2]-=al*(A-k);D[1]-=al*(B-l);D[0]-=be
h=chi-A*l-B*k+2*k*l
HH=L[3]-k*L[5]-l*L[6]
def top(P,wt={'z':1,'f':1,'g':1,'r':1,'u':2,'v':2,'al':1,'t':2}):
    ee=P.to_dict();weights=[wt.get(v,0) for v in vs]
    ws={e:sum(u*v for u,v in zip(e,weights) if u) for e in ee}
    return max(ws.values(),default=-1)
def subs(P,d):
    return P.compose(*[d.get(q,q1) for q,q1 in zip(vs,gs)])
F,G,p11,p10,p9,de=gs[14:20]
ss=dict(f=f+(F-L[6])/3,g=g+(G-L[5])/3,al=de-2*z)
ss['r']=subs(r+(P[11]-p11)/2,ss)
ss['u']=subs(u+(P[10]-p10)/2,ss)
ss['v']=subs(v+(P[9]-p9)/2,ss)
def rep(p):return subs(p,ss)
J0=HH+P[11]/2+3*h*z
def py(poly):return sum(w*x**j for j,w in enumerate(poly))
U=x**4+(A-k)*x**2+(B-l)*x
Vx=py(V);Wx=py(W);Lx=py(L)
K=Vx-U*Wx-h*x**3
RHS=al*(h*x**3*Vx-U*Lx)+al**2*U*K-al**3*U**2+(Vx-al*U)*((P[10]+al*L[6])*x**2+(P[9]+al*(L[5]-A*h))*x)-be*(Lx-al*h*x**3)
RHS=cv(RHS,11)
B2=A-2*k;B1=B-2*l
def bar3(X):return qij(X,3)-k*qij(X,5)-l*qij(X,6)
def qeq(X,j):return bar3(X) if j==0 else qij(X,j)
assert 24*h==15*B2*B1+8*p-7*M*N
for i,bj in [(10,u),(9,v)]:
    assert not cf(P[i],'t',1) and top(P[i])<=2
    for nr in ['u','v']:
        assert (P[i]+2*bj).derivative(vs.index(nr))==0
    assert top(R[i])<=5
assert top(R[11])<=4 and not cf(R[11],'t',2)
assert top(Q[0])<=5 and all(top(pp0)<=4 for pp0 in Q[1:])
assert [rep(q0) for q0 in (L[6],L[5],P[11],P[10],P[9])]==[F,G,p11,p10,p9]
for jj,bj,zz in [(6,B2,F),(5,B1,G),(0,h,0)]:
    assert top(qeq(R,jj))<=6 and cf(qeq(R,jj),'t',3)==bj
    if jj:
        assert top(qeq(P,jj))<=3 and cf(qeq(P,jj),'t',1)==2*L[jj]
        assert not cf(qeq(P,jj),'t',2)
wt={'de':1,'z':1,'F':1,'G':1,'p11':1,'p10':2,'p9':2,'be':2}
assert rep(D[4])==3*a*a-2*a*M-de+y[28]
assert top(rep(D[2]-k*D[4])+B2*de+2*F/3,wt)<=0
for j,pivot,lead3,lin in [(6,2*F,3*B2,0),(5,2*G,3*B1,0),(0,2*J0-2*p11-6*h*z,6*B2*B1,(de-2*z)*h)]:
    for pp0,coeff in [(P,pivot),(RHS,lin)]:
        rem=rep(qeq(pp0,j))-coeff*t
        assert rem.degrees()[vs.index('t')]<=0 and top(rem,wt)<=3
    assert cf(rep(qeq(RHS,j)),'z',3)==lead3
    assert not rep(qeq(RHS,j)).derivative(vs.index('be')).derivative(vs.index('be'))
ob=rep((V[4]-A*A)*P[11]+B*P[10]+A*P[9]-P[7]-al*HH)
assert ob.derivative(vs.index('z'))==3*h*(de-2*z)-p11
assert ob.derivative(vs.index('de'))==-rep(HH)
assert top(J0)<=0 and J0.derivative(vs.index('y23'))==QQ(1,2)
assert not J0.derivative(vs.index('y19')) and ob.derivative(vs.index('y19'))==-1
print("IV large-constant corner: cuts, 6*B2*B1 and triangular exceptional locus",flush=True)


names='A B C D E J k l W0 L0 L1 L2 L3 L4 F G chi al be e2 e1 t'.split()+['p'+str(i) for i in range(12)]+['r'+str(i) for i in [0,1,2,4,8]]+['x']
ct=CT.get(names,ordering='lex')
gg=ct.gens()
A,B,C,D,E,J,k,l,W0,L0,L1,L2,L3,L4,F,G,chi,al,be,e2,e1,t=gg[:22]
pp=gg[22:34];rr=gg[34:39]
x=gg[-1]
idx=[3,5,6,7,9,10,11]
free=[0,1,2,4,8]
U=x**4+(A-k)*x**2+(B-l)*x
W=x**4+k*x**2+l*x+W0
p=101
def cf(R,j):return ct.from_dict({e[:-1]+(0,):v for e,v in R.to_dict().items() if e[-1]==j})
def evalat(w,cap):
 return w(*[cap.get(s,0) for s in names])
def make(V,L,h,a,b,t0):
    K=V-U*W-h*x**3
    base=h*x**3*V-U*L
    if t0=='beta':
        rhs=a*base+a**2*U*K-a**3*U**2+(V-a*U)*(e2*x**2+e1*x)-(pp[6]*x**6+pp[5]*x**5+pp[3]*x**3)
    elif t0=='c':
        rhs=a*base+t*a**2*U*K-t**2*a**3*U**2+(V-t*a*U)*(e2*x**2+e1*x)-b*(L-t*a*h*x**3)
    else:
        rhs=t**2*base+t*U*K-U**2+t*(t*V-U)*((pp[10]*t+F)*x**2+(pp[9]*t+G-A*h)*x)-b*(L-pp[11]*x**3)
    return rhs-cf(rhs,8)*V
def charts(tag):
    hh=chi-A*l-B*k+2*k*l
    Ps=sum(pp[i]*x**i for i in free)
    Rs=sum(rr[i]*x**j for i,j in enumerate(free))
    if tag=='alpha':
        hh=t*pp[11]
        ch=hh+A*l+B*k-2*k*l
        L3s=k*G+l*F+t*((C-A**2)*pp[11]+B*pp[10]+A*pp[9]-pp[7])
        L=L0+L1*x+L2*x**2+L3s*x**3+L4*x**4+G*x**5+F*x**6
        co=['be','F','G']+['p'+str(i) for i in idx]
    elif tag=='beta':
        ch=chi
        L=L0+L1*x+L2*x**2+(t*pp[3]+al*hh)*x**3+L4*x**4+t*(pp[5]*x**5+pp[6]*x**6)
        co=['chi','al','e2','e1','p3','p5','p6']
    else:
        ch=chi
        L=-W0*E+L1*x+L2*x**2+L3*x**3+L4*x**4+G*x**5+F*x**6
        co=['chi','al','be','e2','e1','F','G','L3']
    V=x**8+A*x**6+B*x**5+C*x**4+ch*x**3+D*x**2+J*x+E
    P0=Ps+pp[8]*(V-x**8)
    R0=Rs+rr[-1]*(V-x**8)
    rhs=make(V,L,hh,al,be,tag)
    bq=rhs-sum(cf(rhs,j)*x**j for j in [0,1,2,4])
    obs=[]
    T=W*V+L
    if tag=='alpha':
        P0=sum(pp[i]*x**i for i in range(12))
        obs=[cf(rhs-t**3*(P0-pp[8]*V),j) for j in (6,5,3)]
    elif tag=='beta':P0+=bq
    else:R0+=bq;P0+=t*bq
    Y0=V*T**2+T*P0+R0
    variables=names[:12]+['L4','t']+['p'+str(i) for i in free]+['r'+str(i) for i in free]+co
    if tag=='c':variables.remove('L0')
    assert len(variables)==31+len(obs)
    return Y0,obs,variables
def test(tag):
    Y0,obs,vs=charts(tag)
    cap={ss:(i+1)**2+3*i+2 for i,ss in enumerate(names)}
    cap['t']=0
    if tag=="alpha":
        cap['be']=1
        uu=cap['A']-2*cap['k'];vv=cap['B']-2*cap['l']
        cap['F']=-uu;cap['G']=-vv;cap['p11']=2*uu*vv
        assert not any(evalat(pp0,cap) for pp0 in obs)
    def col(c,i):
        return int(evalat(c.derivative(names.index(i)),cap))%p
    rows=obs+[cf(Y0,j) for j in range(31)]
    mat=MM([[col(u,i) for i in vs] for u in rows],p)
    assert int(mat.det())=={"alpha":48,"c":66,"beta":17}[tag]
for tag in ['alpha','c','beta']:test(tag)
print("V transverse charts alpha, c, beta: 48,66,17 mod 101",flush=True)
ch=chi
h=ch-A*l-B*k+2*k*l
V=x**8+A*x**6+B*x**5+C*x**4+chi*x**3+D*x**2+J*x+E
L=L0+L1*x+L2*x**2+L3*x**3+L4*x**4+G*x**5+F*x**6
T=W*V+L
K=V-U*W-h*x**3
RHS=al*(h*x**3*V-U*L)+al**2*U*K-al**3*U**2+(V-al*U)*(e2*x**2+e1*x)-be*(L-al*h*x**3)
P=sum(pp[i]*x**i for i in free)+sum((cf(RHS,i)+(pp[8]-cf(RHS,8))*cf(V,i))*x**i for i in idx)
assert cf(P,11)==al*h and cf(P,10)==e2-al*F and cf(P,9)==e1+al*(A*h-G)
assert (C-A*A)*cf(P,11)+B*cf(P,10)+A*cf(P,9)-cf(P,7)==al*(L3-k*G-l*F)
R=sum(rr[i]*x**j for i,j in enumerate(free))+sum(rr[-1]*cf(V,j)*x**j for j in idx)
Y=T**2*V+T*P+R
D8=V-al*U-be
Q0=T+al*D8-al*K+2*al**2*U+be*W+e2*x**2+e1*x
S=T*V+P-D8*Q0
Q0+=cf(S,8)
FF=S-cf(S,8)*D8
assert all(not cf(FF,i) for i in range(21) if i not in (4,2,1,0))
RR=R-rr[-1]*D8
assert all(not cf(RR,i) for i in range(12) if i not in (4,2,1,0))
assert Y==D8*(T*Q0+rr[-1])+T*FF+RR
MM0=(T+Q0)/2; NN=(T-Q0)/2; q=cf(NN,8)
assert cf(MM0,7)==chi+A*cf(MM0,9)+B*cf(MM0,10)-2*A*B
assert all(not cf(NN-q*D8,i) for i in range(13) if i not in (4,2,1,0))
if '--cross' in sys.argv:
    import tail_signs as old
    for seed in [-7,1,4]:
        cp={ss:(i+seed+1)*(2*i-seed)-5 for i,ss in enumerate(names)}
        def read(pp0,ii):return [evalat(cf(pp0,j),cp) for j in ii]
        low=[4,2,1,0]
        xx=read(D8,[6,5,4,3,2,1,0])+read(MM0,[10,9,8,6,5,4,3,2,1,0])+[evalat(q,cp)]+read(NN-q*D8,low)+read(FF,low)+[evalat(rr[-1],cp)]+read(RR,low)
        assert list(old.b_output(xx))==read(Y,range(33))
    print("raw ordered B cross: 3 full 33-coefficient checks",flush=True)
print("VI symbolic factor readback: 31 variables, exact identity")

# Last dimension cut in section 6: no generic-rank hypothesis on G.
ch0=A*l+B*k-2*k*l
V0=V+(ch0-chi)*x**3
Lx=L+(k*G+l*F-L3)*x**3-L0-W0*E
Z0=-U*Lx+al*U*(V0-U*W)-al**2*U**2+(V0-al*U)*(F*x**2+G*x)-be*Lx
Z0-=cf(Z0,8)*V0
s6,s5,s3=[cf(Z0,i) for i in (6,5,3)]
assert s6.derivative(names.index('L2'))==-1 and not s6.derivative(names.index('L1'))
assert s5.derivative(names.index('L1'))==-1 and not s5.derivative(names.index('L2'))
repl=list(gg)
repl[names.index('L2')]+=s6
repl[names.index('L1')]+=s5
assert s3.compose(*repl).derivative(names.index('D'))==G
print("c-axis dimension cut: -1,-1 and residual slope G")
