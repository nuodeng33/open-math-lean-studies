"""Universal low-slice reconstruction checks over Q, independent of the former script."""
import sys
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat
if not __debug__:raise RuntimeError("assertions required")
X=Poly([0,1])
E=[X**4,X**2,X]
Y7=[X**i for i in (10,9,8,7,6,5,3)]
def pos(F,G):
    A=F//G
    return A-A[0]
def hi(F):return Poly([F[i] if i>=11 else 0 for i in range(33)])
def lo(F):return sum(F[v.degree()]*v for v in Y7)
def pi(F,H):return sum((F[i]-F[8]*H[i])*X**i for i in (6,5,3))
def res(F,H):return (F%H)[H.degree()-1]
def residue(F,H):return pi(F%H,H)+(F%H)[7]*X**7
def decomp(D,H,L):
    def vec(G):return [G[k] for k in (6,5,3)]
    B=Mat([vec(pi(v*L,H)) for v in E]).transpose()
    p=B.solve(Mat([[z] for z in vec(pi(D,H))]))
    x=sum(p[i,0]*v for i,v in enumerate(E))
    a=D[8]-x[4]
    w=D-a*H-x*L
    assert not pi(w,H) and not w[8] and w.degree()<=4 and not w[3]
    return x,a,w-w[0]
def fill(F,H,q2,q1,y8,I):
    # Pick exactly the 10,9,8 entries of F and then its 7,6,5,3 remainder.
    g=q2*X**10+q1*X**9+y8*X**8
    return g+I-residue(F+g,H)
def checkA(Y,H,L,e,o,gam,la,c):
    Yhi=hi(Y)
    J=(L+o)*(e+gam); G=H*J;T=H*L
    h=res(H,L);he=res(H,e)
    assert h and he and e!=L
    def calc(la):
        mu=(res(Yhi,G)-la*res(H*L**2,J))/he
        V=pos(Yhi-G**2-la*T**2-mu*H*T,G)/2
        M=G+V
        cubic=la*res(Yhi-M**2,T)-mu**2*h/4
        return cubic,mu,V,M
    cub,mu,V,M=calc(la)
    assert not cub and la<0
    from math import isqrt
    q=Q(isqrt(int((-la).p)),isqrt(int((-la).q)))
    assert q*q==-la
    j=-mu/(2*q);d=j/q
    assert o!=d
    Z=Yhi-M**2+H**2*(q*L+j)**2
    Q0=Z//H
    u,xi,w=decomp(Q0,H,L)
    assert not xi
    def curve(t):
        U=(2*t*e-u)/(2*q)
        r=2*t*(o-d)*e+d*u-w
        r-=r[4]*L
        assert r.degree()<=2 and not r[0]
        return fill(Z,H,r[2],r[1],0,pi(2*t*V-U**2,H))
    assert curve(c)+Y[8]*lo(H)==lo(Y)
    b0=curve(0);b1=(curve(1)-curve(-1))/2
    b2=curve(1)-b0-b1
    assert b2==-pi(e**2,H)/(q*q) and b2
    assert curve(7)==b0+7*b1+49*b2
    fd=[calc(i)[0] for i in range(5)]
    for k in range(3):fd=[b-a for a,b in zip(fd,fd[1:])]
    assert fd[0]==fd[1] and fd[0]

if '--cross' in sys.argv:
    import a_orientation as ao, tail_signs as old
def checkraw(key,Y,H,L,M,N,R=None,v=None,sgn=None):
    if '--cross' not in sys.argv:return
    if key=='A':
        T=H*L
        A=H[6]; B=H[5]; chi=H[3]
        D=H-H[4]*X**4-H[2]*X**2-H[1]*X
        T0=T-T[8]*D-T[4]*X**4-T[2]*X**2-T[1]*X
        e=X**4-X**2+2*X;o=T[8]+2
        V=M-(T0+o*D)*e+3*T0
        q=N[12]; j=N[8]
        args=[A,B,chi]+vec(T0,[10,9,6,5,3])+[-1,2,o,-3]+vec(V,[8,6,5,4,3,2,1,0])+[q,j]+vec(N,[4,2,1])+[3,3*T[8]-2]
        w=[ao.QQ(int(a.p),int(a.q)) for a in map(Q,args)]+[ao.QQ(0)]*4
        y=[Q(z.numerator,z.denominator) for z in ao.ordered(w)[0]]
    else:
        args=vec(R,[6,5,4,3,2,1,0])+vec(M,[10,9,8,6,5,4,3,2,1,0])
        q=N[8];a=M[8]-(H*L)[8]
        if key=='B':
            U=sgn*(N-1)
            args+=[sgn*q]+vec(U-sgn*q*R,[4,2,1,0])+vec(v+3,[4,2,1,0])+[-1-3*(a+sgn*q)]
        else:
            b=q*R[0]
            W=2*N+v+2*b*N+b*b-(2+3*a)
            args+=[q]+vec(N-q*R,[4,2,1])+[W[8]]+vec(W-W[8]*R,[4,2,1,0])+[3]
        w=list(map(Q,args))+[Q(0)]*4
        y=old.b_output(w) if key=='B' else old.output(w,-1)
    assert len(w)==31 and all(Y[i]==y[i] for i in [3,*range(5,33)])
def vec(F,ii):return [F[i] for i in ii]
def checkBC(Y,H,L,q,nu,sgn,rtrue):
    Yhi=hi(Y);T=H*L
    h=res(H,L)
    a=res(Yhi,T**2)/(2*h)
    W=pos(Yhi-H*T**2-2*a*H**2*T,T**2)
    R=H+W
    F=Yhi-R*(T+a*H)**2
    K=-res(F,H*T)/h
    assert K==q*q
    lor=Mat([[res(u*v*L,H) for u in E] for v in E])
    assert lor.det()==h
    for u in E:
        H1=H+u;T1=H1*L
        a1=res(Yhi,T1**2)/(2*h)
        W1=pos(Yhi-H1*T1**2-2*a1*H1**2*T1,T1**2)
        R1=H1+W1
        K1=-res(Yhi-R1*(T1+a1*H1)**2,H1*T1)/h
        assert a==a1 and W1==W-3*u
        assert K1+res(W1**2*L,H1)/(3*h)==K+res(W**2*L,H)/(3*h)
    B=pos(F+K*R*H**2,H*T)/2
    G=Yhi-R*((T+a*H+B)**2-K*H**2)
    sig=res(W*L**2,H)
    assert sig
    m=res(G,R*H)/(2*sig)
    V=B+m*L
    N0=m*(pos(W*L**2,R)+a*L)-pos(G,R*H)/2
    R-=2*m
    def item(n):
        U=(N0+n*L)/q
        M=T+a*H+V+n+2*a*m
        D=Yhi//R-M**2+(q*H+U)**2
        assert D.degree()<=8 and not D[7]
        x,d,w=decomp(D,H,L)
        return M,U,x,d,w
    M0,U0,x0,d0,w0=item(0)
    assert U0-U0[4]*L
    def curve(n,s):
        M,U,x,d,w=item(n)
        assert x==x0+(2*n*U0/q+n*n*L/K)
        assert d==d0-2*a*n and w==w0-2*n*V
        F=M+s*(q*H+U)
        z=pos(F*x,R)-L*x+d*U/q-w
        assert z==(a+s*q)*x-pos(x*W*L,R)+d*U/q-w
        r=-z[4]
        y=z+r*L
        b=fill(Yhi,R,y[2],y[1],0,residue(F*x+r*T,R))
        assert b[7]-H[5]*b[10]-H[6]*b[9]==-res(Yhi,R)-res(W*L*x,H)
        return b
    if sgn:assert curve(nu,sgn)+lo(H)*Y[8]==lo(Y)
    else:
        M,U,x,d,w=item(nu)
        assert not x
        def plane(y10,y9,y8,r):return fill(Yhi,R,y10,y9,y8,residue(r*T,R))
        assert plane(Y[10],Y[9],Y[8],rtrue)==lo(Y)
        assert curve(nu,1)==curve(nu,-1)
        a0=plane(0,0,0,0)
        cols=[plane(*(int(i==j) for i in range(4)))-a0 for j in range(4)]
        assert Mat([[z[u.degree()] for u in Y7] for z in cols]).rank()==4
    for s in (1,-1):
        fd=[curve(i,s) for i in range(5)]
        for k in range(3):fd=[b-a for a,b in zip(fd,fd[1:])]
        assert fd[0]==fd[1]==6*s*pi(L**2,H)/(K*q) and fd[0]
def run(j):
    H=X**8+(1+j)*X**6-2*X**5+5*X**4+(3*j-2)*X**3+2*X**2-3*X
    L=X**4+3*X**2+(1+j)*X
    e=X**4-X**2+2*X
    T=H*L
    J=(L+2)*(e-3)
    V=2*X**8+3*X**6-X**5+X**4+2*X**3-3*X**2+4*X
    U=X**4-2*X**2+3*X
    c=Q(-5,3);q=Q(4,3)
    Y=(H*J+V+c)**2-(H*(q*L+1)+U)**2+3*T-2*H
    checkraw('A',Y,H,L,H*J+V+c,H*(q*L+1)+U)
    checkA(Y,H,L,e,2,-3,-q*q,c)
    W=X**4-X**2+2*X
    R=H+W+4
    V=-X**4+2*X**2-X
    M=T-2*H+V+Q(3,2)
    N=q*H+U
    nu=Q(3,2)-8
    for s in (-1,1,0):
        F=M+s*N if s else R
        Y=R*(M**2-N**2)+2*N*R+3*T-2*H+F*(2*X**4-5*X**2+X)
        checkraw('B' if s else 'C',Y,H,L,M,N,R,2*X**4-5*X**2+X,s)
        checkBC(Y,H,L,q,nu,s,Q(3))
for j in (2,3,4):run(j)
print('Rational reconstruction, A selector and quadratic curve, B paired cubics, C affine planes OK.')

if '--cross' in sys.argv:print('Cross: A, both B orders and C agree on all nonfree coefficients.')
