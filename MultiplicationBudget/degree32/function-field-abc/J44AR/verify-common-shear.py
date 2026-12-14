"""J44AR. Common upper projection and the same three lower coordinates.
Read J44AP, AF, D and AH for the proper degree theorems being used.
This file checks identities and changes of variables, not universal coverage.
Requires python-flint; use python3 -B verify-common-shear.py --cross.
"""
import sys
if not __debug__: raise RuntimeError("Do not use -O")
from flint import fmpq as Q,fmpq_poly as Poly,fmpq_mpoly_ctx as Ctx
N=['K','p','d0','a','b','sigma','w6','w5']+['S'+str(i) for i in range(15)]+['R'+str(i) for i in range(3,16)]+['X']
ctx=Ctx.get(N)
K,P,d0,a,b,si,w6,w5,*vv=ctx.gens(); X=vv[-1]
def c(f,i):
    return ctx.from_dict({e[:-1]+(0,):v for e,v in f.to_dict().items() if e[-1]==i})
def divq(f,m,n,j):
    q=0
    for i in range(m-n,j-1,-1):
        t=c(f,i+n)*X**i
        f-=t*d
        q+=t
    return q
def proj(f,lo):return ctx.from_dict({e:v for e,v in f.to_dict().items() if e[-1]>=lo})
S=X**16+sum(X**i*f for i,f in enumerate(vv[:15]))
R=sum(X**(3+i)*f for i,f in enumerate(vv[15:-1]))
x,y,z=vv[14],vv[13],vv[11]
A=x-2*a;B=y-2*b
chi=z-2*A*b-2*B*a-2*a*b
L=X**4+a*X**2+b*X+si
D=X**8+A*X**6+B*X**5+chi*X**3+d0
D+=c(S-D*L**2,12)*X**4
D+=(c(S-D*L**2,10)-2*w6)*X**2
D+=(c(S-D*L**2,9)-2*w5)*X
d=D
T=S-D*(L**2-K/4)
W=w6*X**6+w5*X**5
for i in range(4,-1,-1):
    Z=divq(P*R+W**2,15,8,i+4)
    W+=c(T-2*L*W-Z,i+4)*X**i/2
Z=divq(P*R+W**2,15,8,0)
E=T-2*L*W-Z
F=P*R+W**2-D*Z
assert not proj(E,4) and not proj(F,8)
eq=[c(E,i) for i in [3,2,1]]+[c(F,7)]
dW=c(W,3)+c(Z,7)-(y-3*b)*w6-(x-3*a)*w5
assert dW.derivative(1)==vv[-2]/2
low=[c(E,0),c(F,6),c(F,5),c(F,3),dW]
def sub(f,idx):
    return f.subs({i:0 for i in idx})
def det(m):
    if len(m)==1:return m[0][0]
    return sum((-1)**i*f*det([r[:i]+r[i+1:] for r in m[1:]]) for i,f in enumerate(m[0]))

u,v=w6,w5; p=x-4*a;l=y-4*b
f,g,h,j=[sub(e,[6,7]) for e in eq]
r=sub(eq[1].derivative(6),[6,7]);s=sub(eq[2].derivative(6),[6,7])
C=-s/2
assert eq[0]==f-2*u*v
assert eq[1]==g+r*u+(p+a)*u**2-v**2
assert eq[2]==h+s*u+r*v+(l+b)*u**2+2*p*u*v
assert dW==C-l*u-p*v
assert C==c(W,3)+c(Z,7)-b*u-a*v

h0=z-3*a*y-3*b*x+12*a*b

Delta=C**2-h0*f
assert C==-f.derivative(5)/2
assert f.derivative(5).derivative(5)==2*h0
assert Delta.derivative(N.index('R11'))==P*h0
for nm in ('d0','w6','w5','sigma','R10','R9','R8','R7','R6','R5','R3'):
    assert not Delta.derivative(N.index(nm))
assert sub(Delta,range(8,len(N)-1))==-36*K*a*a*b*b+28*a**6*b**2+80*a**3*b**4+4*b**6
aa=Q(-3,8);bb=Q(3,8)
dlim=28*aa**6*bb**2+80*aa**3*bb**4+4*bb**6
assert dlim==Q(-257337,4194304)
for i,eqi in enumerate(eq):
    for j,slot in enumerate((11,10,9,7)):
        if j>=i:
            assert eqi.derivative(N.index('R'+str(slot)))==([ -P,-P,-P,P][i] if j==i else 0)
# Fourth/fifth gate tests: D*_6=A+u/delta, D*_5=B+v/delta.
J=2*u*v;dB=dW
aa4=A*J+u*dB;bb4=B*J+v*dB
cc4=chi*J+(C+b*u+a*v)*dB
kd=(x-a)*J-aa4;ld=(y-b)*J-bb4
assert cc4*J-aa4*ld-bb4*kd+2*kd*ld==J*(h0*J+(2*C-l*u-p*v)**2-C**2)
assert cc4-aa4*b-bb4*a+2*a*b*J==h0*J+C*dB
assert cc4*J+aa4*ld+bb4*kd==(z-a*(y-b)-b*(x-a))*J**2
print('A: all four triangular pivots, both gate pivots; limit Delta/z^18 =',dlim)

# Identity of the two-leaf orientation signs: no approximate radicals.
g,hb,uu,vv,dd,ll,qq,rr=ctx.gens()[:8]
# r/u=ll+e*g, s/v=-ll+e*g, write g=e*gamma, hb=h/(uv).
# 4g times the derivative of 3/2*(r/u-d,s/v-d).
N11=N21=3*(hb*dd-2*g)
N12=6*(g+ll);N22=6*(-g+ll)
assert N11*N22-N12*N21==36*g*(2*g-hb*dd)
assert det([[-bb4,-aa4,J],[rr*0,uu,rr*0],[vv,rr*0,rr*0]])==-uu*vv*J
print('B: 2x2 and 3x3 orientation determinants OK')

X=Poly([0,1])
def res(F,G):return (F%G)[G.degree()-1]/G[G.degree()]
def modE(P):
    return P-sum(P[i]*X**i for i in (0,1,2,4))
def base(Y,A,B):
    k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
    chi=(5*A*B-A*Y[29]-B*Y[30])/2+Y[27]/3-Y[30]*Y[29]/6
    H=X**8+A*X**6+B*X**5+chi*X**3
    L=X**4+k*X**2+l*X;h=chi-A*l-B*k+2*k*l
    a=res(Y,(H*L)**2)/(2*h)
    for i in [4,2,1]:
        H+=(Y-H**3*(L+a)**2)[24+i]/3*X**i
    K0=-res(Y-H**3*(L+a)**2,H**2*L)/h
    return k,l,chi,h,H,L,a,K0
assert base(X**32,Q(1,4),Q(-1,4))[-1]==Q(1297,245760)
print('B/C: K0/z^8 = 1297/245760')
def state(Y,A,B,q,d,r,m):
    k,l,chi,h,H,L,a,K0=base(Y,A,B)
    u,v=2*k-A,2*l-B
    assert h*l*(l-B) and Q(1,2)<u*v/h<2 and K0>q*q>0
    delta=4*(K0-q*q)/3
    s=h*(d**2+delta)/(2*r)
    Z=X**4+(A-k)*X**2+(B-l)*X
    W=d*Z+r*X**2+s*X
    sigma=u*s+v*r-h*d
    assert sigma
    def root(c):
        D=H+W+c
        M0=X**12;T2=Y//D+q**2*D**2
        for i in range(11,-1,-1):
            M0+=(T2-M0**2)[12+i]/2*X**i
        rem=T2-M0**2
        assert rem.degree()<=10
        G=(rem[7]-B*rem[10]-A*rem[9])/2
        return G,D,M0,-(rem[10]*X**2+rem[9]*X)/2
    G0=root(0)[0]; assert root(1)[0]-G0==3*sigma/4
    G,D,M0,S=root(-4*G0/(3*sigma));assert not G
    M=M0+m;n=(m*L+S)/q;N=q*D+n
    Th=M%D
    assert [Th[j] for j in (7,6,5,3)]==[0,-3*r/2,-3*s/2,-3*(l*r+k*s-h*d)/2]
    def pi(F):
        return [F[i]-F[8]*D[i] for i in (6,5,3)]
    def read(Y):
        F=Y//D-M**2+N**2
        assert F.degree()<=8 and not F[7]
        t1,t2,t3=pi(F)
        xi=t1*X**2+t2*X+(l*t1+k*t2-t3)*Z/h
        assert not any(pi(F-L*xi))
        kap=F[8]-xi[4]
        P=M+N
        V0=(Y-P*xi)//D-M*M+N*N-kap*D
        assert not modE(V0)
        Y0=D*(M*M-N*N+kap*D+V0)+P*xi
        assert all((Y-Y0)[j]==0 for j in range(8,33))
        z=V0-kap*n/q
        bB=z[4]
        zeta=z-z[0]-bB*L
        assert zeta.degree()<=2 and not zeta[0]
        T=P-kap/(2*q)
        Q2=M-N+kap/(2*q)
        YM=Y0+bB*Th
        V=V0-bB*(M//D)
        gam=V[0]+kap**2/(4*q**2)-bB*q
        assert not modE(YM-D*T*Q2-T*(xi+bB)-D*(zeta+gam))
        RT=Y%T
        assert RT.degree()<=10
        FF=[RT[7]-A*RT[9]-B*RT[10],u*RT[9],v*RT[10]]
        assert FF==[(Y-Y0)[7],u*zeta[1],v*zeta[2]]
        assert FF==[res(Y*(L+a+q),T),res(Y*u*X**2,T),res(Y*v*X,T)]
        assert not modE(T-(H-W/2)*(L+a+q))
        assert not modE(Q2-T+2*q*D)
        assert not modE((Y//T)-D*Q2-xi-bB)
        assert not res(Y,T)
        return xi,zeta,bB,Y0,T,kap,V0
    xi,zeta,bB,Y0,T,kap,V0=read(Y)
    r7=(Y-Y0)[7]
    b=(Y-Y0)[6]/Th[6]
    YM=Y0+b*Th
    # Mixed triangular graph: fix V3 by choosing beta, exactly at the desired Y6.
    assert YM[6]==Y[6]
    assert ((Y-(M+N)*xi)%D)[7]==r7
    for i in (5,3):
        Ri=(Y-(M+N)*xi)%D
        assert (Y-YM)[i]==Ri[i]-Th[i]*Ri[6]/Th[6]
    assert not modE(YM-D*(M*M-N*N+kap*D+V0-b*(M//D))-b*M-(M+N)*xi)
    # Direct B inverse of the first two V coordinates.
    YB0=Y-zeta[2]*X**10-zeta[1]*X**9
    xi2,zeta2,bB2,Y02,T2,kap2,V02=read(YB0)
    assert not zeta2 and xi2==xi and bB2==bB and T2==T and kap2==kap
    YB=Y02+bB*Th
    Q2=M-N+kap/(2*q)
    gam=(V02-bB*(M//D))[0]+kap**2/(4*q**2)-q*bB
    assert not modE(YB-D*T*Q2-T*(xi+bB)-gam*D)
    assert not read(YB)[1]
    # C high pivot inverse and arbitrary C beta.
    p6,p5,p3=pi(L*xi)
    YC0=Y-p6*X**14-p5*X**13-(p3+B*p6+A*p5)*X**11
    xiC,_,_,Y0C,_,kC,VC=read(YC0)
    assert not xiC
    assert [Y0C[i] for i in (10,9,8)]==[Y[i] for i in (10,9,8)]
    YC=Y0C+b*Th
    assert not modE(YC-D*(M*M-N*N+kC*D+VC-b*(M//D))-b*M)
    return T,D,L,a,H,W
if '--cross' in sys.argv:
    for i in range(16):
        Y=X**32+sum(Q((i+7)*(j+5)%31-15,10**7)*X**j for j in range(3,31))
        A=(Y[30]+1)/4;B=(Y[29]-(1 if (i%2)==0 else -1))/4
        q=Q(1 if i%4<2 else -1,32)
        d=Q(i-8,11);r=Q(((-1)**(i//4))*(i+3),17);m=Q(2-i,13)
        T,D,L,a,H,W=state(Y,A,B,q,d,r,m)
        T2,D2,*_=state(Y,A,B,q,d,r,m+1)
        assert D==D2 and T2-T==(L+a+q)/q
    print('Original charts: 32 rational mixed states; C inverse beta, B quotient/residues and m-pivot OK')
print('PASS (identities only; not a density proof)')
