"""MF-25 J44Z: five-slot charts, actual inverse recovery and first jets."""
import sys
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat
if not __debug__:raise RuntimeError("assertions required")
if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as old
X=Poly([0,1]); Z=0*X; E=[X**4,X**2,X]
tags=[3,*range(5,31)]
def pro(F):return Poly([F[i] if i in tags else 0 for i in range(31)])
def pos(F,G):return (F//G)-(F//G)[0]
def res(F,G):return (F%G)[G.degree()-1]
def vec(F,ix):return [F[i] for i in ix]
def eps(F):return sum((F[i]*X**i for i in (1,2,4)),Z)
def pi(F,H):
    return sum(((F[i]-F[8]*H[i])*X**i for i in (6,5,3)),Z)
def poly(v):return sum((a*b for a,b in zip(v,E)),Z)
def upper(Y):
    S=X**16
    for i in reversed(range(16)):
        S+=((Y-S**2)[i+16]/2)*X**i
    assert (Y-S**2).degree()<=15
    return S
def rank(v):
    return Mat([vec(F,tags) for F in v]).rank()
def head(H,L):
    return H[3]-H[6]*L[1]-H[5]*L[2]+2*L[2]*L[1]
def raw(s,key):
    if key=='A':
        A,B,chi,d,f,t6,t5,t3,al,b,o,gam,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r,k=s
        D=X**8+A*X**6+B*X**5+chi*X**3
        T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        e=X**4+al*X**2+b*X
        M=(T+o*D)*e+gam*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
        N=q*T+j*D+n4*X**4+n2*X**2+n1*X
        Y=M**2-N**2+r*T+k*D
    else:
        A,B,c4,chi,c2,c1,c0,d,f=s[:9]
        D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
        M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
        M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
        q=s[17]
        N=q*D+poly(s[18:21])
        V=poly(s[22:25])+s[25]
        if key=='B':
            N+=s[21]
            Y=D*(M**2-N**2)+V*(M+N)+s[26]*D
        else:
            Y=D*(M**2-N**2+s[21]*D+V)+s[26]*M
        T=M
    if '--cross' in sys.argv:
        if key=='A':
            a=[ao.QQ(int(t.p),int(t.q)) for t in s]+[ao.QQ(0)]*4
            y=[Q(z.numerator,z.denominator) for z in ao.ordered(a)[0]]
        else:
            a=s+[Q(0)]*4
            y=old.b_output(a) if key=='B' else old.output(a,-1)
        assert Y==Poly(y)
    L=X**4+(d-A)*X**2+(f-B)*X
    D0=X**8+A*X**6+B*X**5+chi*X**3
    G=Mat([vec(pi(L*w,D0),(6,5,3)) for w in E]).transpose()
    assert G.det()==-head(D0,L) and G.det()
    psi=G.solve(Mat([[a] for a in vec(pi(T-D0*L,D0),(6,5,3))]))
    H=D0+poly([psi[i,0] for i in range(3)])
    assert not pi(T-H*L,H)
    return Y,H,L,M,N,(e if key=='A' else D)
def decomp(D,H,L):
    def vec(G):return [G[k] for k in (6,5,3)]
    B=Mat([vec(pi(v*L,H)) for v in E]).transpose()
    p=B.solve(Mat([[z] for z in vec(pi(D,H))]))
    x=sum(p[i,0]*v for i,v in enumerate(E))
    a=D[8]-x[4]
    w=D-a*H-x*L
    assert not pi(w,H) and not w[8] and w.degree()<=4 and not w[3]
    return x,a,w-w[0]

t=Poly([0,1])
pr=65521
def mod(r):return int(r.p)*pow(int(r.q),-1,pr)%pr
def guard(*v):assert all(mod(x) for x in v)

def interpolate(f,d):
    # Lagrange samples over Q; nominal degrees certified in README.
    p=Z
    for j in range(d+1):
        v=Poly([Q(f(Q(j)))])
        for i in range(d+1):
            if i!=j:v=v*(t-i)/Q(j-i)
        p+=v
    assert p(d+1)==f(Q(d+1)) and p(-1)==f(Q(-1))
    return p
def scalar(F,B):
    assert F.degree()==2
    b=B%F
    assert b.degree()==1
    guard(F[2],b[1])
    return -b[0]/b[1]
def low(Y):
    return Y-sum(Y[i]*X**i for i in [6,5,3])
def ac(Y,coord,verify=False):
    A,B,c4,p,b=coord
    S=upper(Y);Y0=low(Y)
    x=(S[14]-A)/2;y=(S[13]-B)/2
    z=p*p;bb=p*b
    L=X**4+(x+p)*X**2+(y+b)*X
    e=X**4+(x-p)*X**2+(y-b)*X
    chi=S[11]+2*A*B-A*S[13]-B*S[14]-2*x*y+2*bb
    H0=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3
    F=S//H0
    D=F[4]-x*x
    q0=y*z**3+(y*D-F[1]-x*bb)*z**2-bb*(x*D+y*y-F[2])*z+bb**3
    C=Mat([[2*A-S[14],2*B-S[13]],[z*z,-bb*z]])
    guard(C.det(),A,B,p,b)
    hh=C.solve(Mat([[-res(S,H0)],[-q0]]))
    H=H0+hh[0,0]*X+hh[1,0]*X**2
    assert not res(S,H) and head(H,L) and head(H,e)
    guard(head(H,L),head(H,e),y,2*A-S[14])
    F=S//H
    assert F[6]==2*x and F[5]==2*y and F[3]==2*x*y-2*bb
    m=(D+z)/2;v=(2*x*m+y*y-b*b-F[2])/(2*p)
    o,g=m+v,m-v
    J=(L+o)*(e+g);G=H*J;T=H*L
    assert F-J==F[0]-J[0]
    def dat(r):
        mu=(res(Y0,G)-r*res(H*L**2,J))/head(H,e)
        V=pos(Y0-G**2-r*T**2-mu*H*T,G)/2
        E0=Y0-(G+V)**2-r*T**2-mu*H*T
        assert E0.degree()<=16 and not E0[15]
        return mu,V,E0
    F2=interpolate(lambda r:res(Y0-dat(r)[1]**2,H),2)
    B3=interpolate(lambda r:r*res(dat(r)[2],T)-dat(r)[0]**2*head(H,L)/4,3)
    r=scalar(F2,B3)
    guard(r)
    mu,V,E0=dat(r)
    d=mu/(2*r)
    guard(o-d,(e-L)[2])
    F0=E0-r*d*d*H**2
    Ql=F0//H
    R=Ql%(L+d)
    c=R[2]/(2*(o-d)*(e-L)[2])
    u=pos(2*c*J-Ql,L+d)
    pp=pi(2*c*V+u*u/(4*r),H)-pi(F0%H,H)
    ans=[F2(r),R[1]-2*c*(o-d)*(e-L)[1],pp[6]-Y[6],pp[5]-Y[5],pp[3]-Y[3]]
    if verify:
        q=verify
        assert r==-q*q and not R[3] and not any(ans)
        M=G+V+c
        N=q*H*(L+d)+u/(2*q)
        D0=H0-c4*X**4
        T0=T-T[8]*D0-eps(T)
        corr=M-(T0+(o+T[8])*D0)*e-g*T0
        assert corr.degree()<=8 and not corr[7]
        out=Y-M*M+N*N
        args=[A,B,chi]+vec(T0,[10,9,6,5,3])+[e[2],e[1],o+T[8],g]+vec(corr,[8,6,5,4,3,2,1,0])+[q,q*(T[8]+d)]+vec(N,[4,2,1])+[out[12],out[8]]
        assert not pro(raw(args,'A')[0]-Y)
        return ans,args
    return ans

def bc(Y,coord,key,verify=False):
    A,B,c4,p,b=coord
    Y0=low(Y)
    k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
    chi=(5*A*B-A*Y[29]-B*Y[30])/2+Y[27]/3-Y[30]*Y[29]/6
    Hb=X**8+A*X**6+B*X**5+chi*X**3
    L=X**4+k*X**2+l*X;h=head(Hb,L)
    T=Hb*L;a=res(Y0,T**2)/(2*h)
    H0=Hb+pos(Y0-Hb*T**2-2*a*Hb**2*T,T**2)/3
    T=H0*L;K0=-res(Y0-H0*(T+a*H0)**2,H0*T)/h
    q=p*A;R=b*B
    w=3*(H0[4]-c4);t1=(3*h*(K0-q*q)+h*w*w)/(2*R)
    W=w*X**4+(R+(A-k)*w)*X**2+(t1+(B-l)*w)*X
    H=H0-W/3;T=H*L;D0=H+W
    guard(A,B,q,R,h)
    assert H[4]==c4 and W==pos(Y0-H*T**2-2*a*H**2*T,T**2)
    F=Y0-D0*(T+a*H)**2
    assert q*q==-res(F,H*T)/h
    B0=pos(F+q*q*D0*H**2,H*T)/2
    G=Y0-D0*((T+a*H+B0)**2-q*q*H**2)
    sig=res(W*L**2,H)
    guard(sig)
    m=res(G,D0*H)/(2*sig)
    V=B0+m*L
    N0=m*(pos(W*L**2,D0)+a*L)-pos(G,D0*H)/2
    D=D0-2*m
    def dat(s):
        U=N0/q+s*L;N=q*H+U
        M=T+a*H+V+q*s+2*a*m
        F=Y0//D-M**2+N**2
        assert F.degree()<=8 and not F[7]
        x,xi,u=decomp(F,H,L)
        P=M+N
        z=(a+q)*x-pos(x*W*L,D)+xi*U/q-u
        z-=z[4]*L
        assert z.degree()<=2 and not z[0]
        return U,N,M,x,xi,u,z
    F2=interpolate(lambda s:res(Y0,D)+res(W*L*dat(s)[3],H),2)
    assert F2[2]==sig
    if key=='B':
        G2=interpolate(lambda s:dat(s)[6][2],2)
    else:
        G2=interpolate(lambda s:dat(s)[3][2],2)
    s=scalar(F2,G2)
    U,N,M,x,xi,u,z=dat(s)
    if key=='B':
        x4=(a+q)*x-pos(x*W*L,D)+xi*U/q-u
        r=-x4[4]
        F=(M+N)*x+r*T
        pp=(F-Y0)%D
        ans=[F2(s),z[1],pp[6]-Y[6],pp[5]-Y[5],pp[3]-Y[3]]
    else:
        guard((T%D)[6])
        r=((Y0%D)[6]+Y[6])/(T%D)[6]
        F=r*T
        pp=(F-Y0)%D
        ans=[F2(s),A*A*B*x[4],A*A*B*x[1],pp[5]-Y[5],pp[3]-Y[3]]
    if verify:
        assert not any(ans) and not pp[7]
        assert not (z if key=='B' else x)
        v=x if key=='B' else u-xi*U/q-r*L
        zeta=xi/q
        target=Y-D*(M**2-N**2)-zeta*N*D-r*T
        target-=v*(M+N if key=='B' else D)
        assert not pro(target-target[8]*H)
        eta=target[8]
        args=vec(D,[6,5,4,3,2,1,0])+vec(M,[10,9,8,6,5,4,3,2,1,0])
        if key=='B':
            args+=[q]+vec(N-zeta/2-q*D,[4,2,1,0])+vec(x+r,[4,2,1,0])+[eta-r*(a+q)+zeta**2/4]
        else:
            uu=N-q*D-2*q*m
            vv=v+(zeta-4*q*m)*uu+2*q*m*(zeta-2*q*m)+eta-r*a
            args+=[q]+vec(uu,[4,2,1])+[q*(zeta-4*q*m)]+vec(vv,[4,2,1,0])+[r]
        assert not pro(raw(args,key)[0]-Y)
        return ans,args
    return ans
def inputs(s,key):
    Y,H,L,M,N,Z0=raw(s,key);A,B=H[6],H[5]
    if key=='A':
        p,b=(L[2]-Z0[2])/2,(L[1]-Z0[1])/2
    else:
        W=Z0-Z0[0]-H
        p=N[8]/A;b=(W[2]-(A-L[2])*W[4])/B
    return Y,[A,B,H[4],p,b]

WX=[2,3,4,2,3]
WF=[25,23,26,27,29]
def replay(s,key):
    Y,coord=inputs(s,key)
    if key=='A':F,bk=ac(Y,coord,s[20])
    else:F,bk=bc(Y,coord,key,True)
    assert bk==s and not any(F)
    chart=lambda y,v:ac(y,v) if key=='A' else bc(y,v,key)
    # Dual increment modulo p^2, computed using rationals with p-unit divisors.
    J=[]
    for j in range(5):
        v=[q+pr*int(i==j) for i,q in enumerate(coord)]
        J.append([mod(r/pr) for r in chart(Y,v)])
    det=mod(Mat(J).det())
    assert det
    # Perturb the shape off the inverse, test the two exact translation coordinates and all weights.
    v=[a+Q(i+1,13) for i,a in enumerate(coord)]
    f=chart(Y,v)
    ff=chart(Y+3*X**5-7*X**3,v)
    assert ff==f[:3]+[f[3]-3,f[4]+7]
    Ys=Poly([Y[i]*2**(32-i) for i in range(33)])
    assert chart(Ys,[a*2**w for a,w in zip(v,WX)])==[a*2**w for a,w in zip(f,WF)]
    return det,Y,coord
for key in 'ABC':
    ds=[]
    for j in (1,2):
        s=[Q((i+5*j)*(i+1)-2*j,37+2*j) for i in range(27)]
        i0,i1={'A':(20,25),'B':(17,22),'C':(17,21)}[key]
        d0,Y,v=replay(s,key)
        u=s[:];u[i0:i1]=[-z for z in u[i0:i1]]
        d1,Y1,v1=replay(u,key)
        assert v1==v if key=='A' else v1==v[:3]+[-v[3],v[4]]
        if key=='A':assert Y==Y1 and d0==d1
        if key=='C':assert Y==Y1 and (d0+d1)%pr==0
        if key=='B':assert pro(Y-Y1)
        ds.append((d0,d1))
    print(key,'all guards and exact raw round trips OK; reduced Jacobians mod',pr,ds)
print('Weights',WX,'->',WF,'; final two coordinates translate; no global-coverage claim.')
if '--cross' in sys.argv:print('Upstream A, B and C: 12 forward and 12 restored full polynomial comparisons OK.')
