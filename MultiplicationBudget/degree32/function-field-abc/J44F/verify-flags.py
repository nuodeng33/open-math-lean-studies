"""Joint affine flags: no numerical root solver; rational round trips and identities."""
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
    S=upper(Y)
    T=H*L
    W=[H,T]+E
    assert rank([a*b for i,a in enumerate(W) for b in W[:i+1]])==13
    assert H[0]==T[0]==0 and res(H,L)==head(H,L)
    if key=='A':
        aform(Y,S,H,L,M,N,e)
    else:
        bcform(Y,S,H,L,M,N,D,key)
def common(F,H):
    assert F.degree()<=16 and not F[15] and not res(F,H)
    A=F//H
    assert not A[7]
    return A,pi(F%H,H)
def aform(Y,S,H,L,M,N,e):
    T=H*L
    F=S//H
    assert not res(S,H) and 2*H[6]!=S[14]
    x,y=F[6]/2,F[5]/2
    p=(L[2]-e[2])/2; z=p**2; b=x*y-F[3]/2
    assert p and b and p*(L[1]-e[1])/2==b and y
    D=F[4]-x*x
    assert y*z**3+(y*D-F[1]-x*b)*z**2-b*(x*D+y*y-F[2])*z+b**3==0
    m=(D+z)/2
    w=(2*x*m+y*y-b*b/z-F[2])/(2*p)
    o,g=m+w,m-w
    J=(L+o)*(e+g)
    assert not pos(F-J,Poly([1]))
    G=H*J; q=N[12]; j=N[8]-q*T[8]; t=j/q
    assert res(H*L,J)==res(H,e)==head(H,e) and res(H,e)
    assert o!=t and e!=L
    def vform(la):
        mu=(res(Y,G)-la*res(H*L**2,J))/res(H,e)
        V=pos(Y-G**2-la*T**2-mu*H*T,G)/2
        R=Y-(G+V)**2-la*T**2-mu*H*T
        assert V.degree()<=8 and not V[7] and R.degree()<=16 and not R[15]
        assert res(R,H)==res(Y-V**2,H)
        return mu,V
    mu,V=vform(-q*q)
    assert mu==-2*q*j and G+V==M-M[0]
    v0=vform(0)[1];v1=vform(1)[1]-v0
    assert res(v1**2,H) and vform(2)[1]==v0+2*v1
    F0=Y-(G+V)**2+H**2*(q*L+j)**2
    Ql,th=common(F0,H)
    R=Ql%(L+t)
    assert R-R[0]==2*M[0]*(o-t)*(e-L)
    U=pos(2*M[0]*J-Ql,L+t)/(2*q)
    assert U==N-H*(q*L+j) and U==eps(U)
    assert th==pi(2*M[0]*V-U**2,H)
def bcform(Y,S,H,L,M,N,D,key):
    T=H*L; h=res(H,L)
    A,B=H[6],H[5]
    assert 2*L[2]+3*A==Y[30] and 2*L[1]+3*B==Y[29]
    assert (Y-H*T**2).degree()<=28 and not (Y-H*T**2)[27]
    assert H[3]==(5*A*B-A*Y[29]-B*Y[30])/2+Y[27]/3-Y[30]*Y[29]/6
    a=res(Y,T**2)/(2*h)
    W=pos(Y-H*T**2-2*a*H**2*T,T**2)
    R=H+W
    assert D-D[0]==R and W==eps(W)
    F=Y-R*(T+a*H)**2
    K=-res(F,H*T)/h
    q=abs(N[8]); sgn=1 if N[8]>0 else -1
    assert K==q*q and K
    B0=pos(F+K*R*H**2,H*T)/2
    G=Y-R*((T+a*H+B0)**2-K*H**2)
    sig=res(W*L**2,H)
    assert sig and sig==res(W*L**2,R)
    m=res(G,R*H)/(2*sig)
    V=B0+m*L
    assert M-M[0]==T+a*H+V and V==eps(V)
    N0=m*(pos(W*L**2,R)+a*L)-pos(G,R*H)/2
    U=sgn*(N-N[0])-q*H
    n=(q*U-N0)[4]
    assert q*U==N0+n*L and U==eps(U)
    assert res(Y,H)==res(W*(V**2-U**2),H)
    P=T+(a+q)*H+V+U
    Q0=T+(a-q)*H+V-U
    la=-2*m; mu=2*n
    F0=Y-R*P*Q0-la*P*Q0-(mu-2*a*la)*Q0*R
    Ql,th=common(F0,H)
    W0=[H,T,(P-Q0)*R]
    assert rank(W0+ [v*e for v in (P,Q0,R) for e in E])==11
    for t in P,Q0,R:assert rank(W0+[t*e for e in E])==6
    if key=='B':
        k=a+sgn*q
        rem=Ql%(L+k)
        assert ((q*R+U)%(L+k))[3]==q*h
        z=rem[3]/(2*q*h)
        Wp=Ql-2*z*(q*R+U)
        assert (Wp%(L+k)).degree()<=0
        u=pos(Wp,L+k)
        assert th==pi(2*z*U*W+(V+sgn*U)*u,H)
    else:
        assert not pi(Ql,H)
        z=Ql[8]/(2*q)
        u=pos(Ql-2*z*(q*R+U),Poly([1]))
        assert u==eps(u)
        assert rank([pi(W*L,H),th-pi(W*(2*z*U+u),H)])==1
    ell=U-q*W
    mat=Mat([vec(pi(ell*e,H),(6,5,3)) for e in E]).transpose()
    assert mat.det()
    w=mat.solve(Mat([[v] for v in vec(pi(W*L,H),(6,5,3))]))
    d=poly([w[j,0] for j in range(3)])
    assert d and q*d+L and rank(W0+[P*d-Q0*d-2*R*(q*d+L)])==3
for key in 'ABC':
    for j in range(1,4):
        v=[Q((i+5*j)*(i+1)-2*j,37+2*j) for i in range(27)]
        raw(v,key)
        if key=='B':
            v[17:22]=[-t for t in v[17:22]]
            raw(v,key)
    print(key,'canonical H, high moments, 11-dimensional low readout: exact rational identity checks passed')
if '--cross' in sys.argv:print('Cross: 3 original charts, unchanged rational source coordinates.')
