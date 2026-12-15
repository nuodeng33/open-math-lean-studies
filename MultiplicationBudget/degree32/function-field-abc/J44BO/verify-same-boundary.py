"""J44BO: necessary simultaneous lines at one and the same boundary value.
Exact arithmetic; Python 3, SymPy 1.14 and python-flint 0.9. No network.
--cross adds original A/B/C high and true readout checks over Q.
"""
import sys
import sympy as S
from flint import nmod_poly, nmod_mat, fmpq as Rat, fmpq_poly as Poly, fmpq_mat
if not __debug__: raise RuntimeError('assertions required')
I=[3,*range(5,31)]
t,r,k,Aa,Bb,Q,V,x,y,z,j,h,m12,m10,m9,m7,n6,n5,n3=S.symbols(
    't r k alpha beta gamma V x y z j h M12 M10 M9 M7 n6 n5 n3')
variables=[Aa,Bb,Q,V,r]
def rescale():
    a=Aa/t; b=Bb/t; q=t**2*Q
    A=1/t; B=r/t; chi=k/t
    d=x-a; f=y-b; g=z-a*f-b*d
    D=[x-2*a,y-2*b,z-2*a*y-2*b*x+6*a*b]
    m=m12-a*d
    H6=m10-b*f-d*m
    H5=m9-a*g-f*m
    H3=m7-g*m-a*H5-b*H6
    E=[t**2*(g-chi-A*f-B*d+2*A*B),q*g-h]
    for s,n,H,c,C in zip([t,t,t*t],[n6,n5,n3],[H6,H5,H3],[A,B,chi],D):
        E.append(s*(n-q*H-j*C-V*(c-C)))
    E=[S.expand(e) for e in E]
    assert all(e.is_polynomial() and S.degree(e,k)<=1 for e in E)
    a,b=Aa,Bb
    expected=[2*a*b+b+r*a+2*r,2*Q*a*b-h,-Q*a**3+2*j*a-V*(1+2*a),
              Q*a*a*b+2*j*b-V*(r+2*b),2*Q*a**3*b-6*j*a*b+6*V*a*b]
    E0=S.Matrix([e.subs(t,0) for e in E])
    assert all(S.expand(e)==0 for e in E0-S.Matrix(expected))
    assert [S.diff(e,k) for e in E]==[-t,0,0,0,-V*t]
    u,v,c,R=S.symbols('u v c R')
    # Reduced variables u=1/alpha,v=r/beta,c=gamma alpha beta,R=c alpha/beta.
    reduced=S.Matrix([2+u+v+2*u*v, 2*c-h, 2*j-R-V*(u+2),
                      2*j+R-V*(v+2), 2*R-6*j+6*V])
    sub={u:1/a,v:r/b,c:Q*a*b,R:Q*a*a}
    assert all(S.cancel(e)==0 for e in reduced.subs(sub)
               -S.diag(1/(a*b),1,1/a,1/b,1/(a*b))*E0)
    sol={v:-5*u,c:h/2,R:-3*j*u/(1-u),V:j/(1-u)}
    assert all(S.cancel(e)==0 for e in reduced.subs(sol)-S.Matrix([-2*(5*u**2+2*u-1),0,0,0,0]))
    det=S.factor(reduced.jacobian([u,v,c,R,V]).det().subs(sol))
    assert S.gcd(S.fraction(det)[0],5*u**2+2*u-1)==1
    print('t=0 five polynomial rows OK; reduced Jacobian',det)
    return E0
def check_det():
    p=101
    X=nmod_poly([0,1],p)
    M=X**16+X**9+X**4+X+1
    N=nmod_poly(list(range(9)),p); j=N[8]; h=N[7]
    us=[u for u in range(p) if (5*u*u+2*u-1)%p==0]
    assert us==[48,93]
    for u in us:
        a=pow(u,-1,p); b=int(-h*(1-u)/(6*j*u*u))
        r=(-5*u*b)%p
        v=X**6+r*X**5
        # At mu=0 after dividing out mu in the k column,
        # remove k X^3 in the mu column; omit -gamma in the last column.
        vals=[]
        for lam in (0,1):
            l=lam-2*N
            rows=([2*M*X**i for i in range(15)]+[l*X**i for i in range(1,9)]
                  +[N,v,X**3,l*(a*X**10+b*X**9)])
            det=int(nmod_mat([[int(R[i]) for i in I] for R in rows],p).det())
            vals.append(det)
        assert vals=={48:[68,86],93:[91,70]}[u]
        print('p=101 u,alpha,beta,r, det(lambda=0,1)',(u,a,b,r),vals)
X=Poly([0,1])
def sqrt_head(Y):
    s=X**16
    for i in range(15,-1,-1):
        s+=(Y-s*s)[16+i]/2*X**i
    return s
def read(H,e,Z):
    # Z is degree <=8, Z7=0. Find J in E_+ such that Z-eJ lies in H+E.
    def pi(F): return [(F-F[8]*H)[i] for i in [6,5,3]]
    basis=[X**i for i in [4,2,1]]
    mat=fmpq_mat([pi(b*e) for b in basis]).transpose()
    assert mat.det()
    c=mat.solve(fmpq_mat([[v] for v in pi(Z)]))
    J=sum((c[i,0]*b for i,b in enumerate(basis)),Poly([]))
    assert not any(pi(Z-e*J))
    return J
def cross():
    import random
    rng=random.Random(31872)
    R=lambda:Rat(rng.randrange(-19,20),rng.randrange(1,16))
    num=0
    for _ in range(40):
        A,B,C,p,f,a,b,q,j,nu,eta,w,lam,mu=[R() for i in range(14)]
        if not A*q: continue
        g=C+A*f+B*p-2*A*B
        H=X**8+A*X**6+B*X**5+C*X**3
        e=X**4+a*X**2+b*X
        L=X**4+(p-A)*X**2+(f-B)*X
        if not (C-a*B-b*A+2*a*b)*(C-(p-A)*B-(f-B)*A+2*(p-A)*(f-B)): continue
        T=X**12+p*X**10+f*X**9+g*X**7+R()*X**6+R()*X**5+R()*X**3
        J=read(H,L,T-H*L)
        assert not any((T-(H+J)*L)[i] for i in [12,11,10,9,7])
        Z=sum((R()*X**i for i in [0,1,2,3,4,5,6,8]),Poly([]))
        n=R()*X**4+R()*X**2+R()*X
        M=(T+nu*H)*e+eta*T+Z
        N=q*T+j*H+n
        K=T+nu*H+read(H,e,Z)
        Y=M*M-N*N+lam*N+(mu/A)*H
        G=K*e+(M-K*e-N)
        assert Y==G*(G+2*N)+lam*N+(mu/A)*H
        S=sqrt_head(Y); x,y,z=M[14],M[13],M[11]
        assert (x,y,z)==(S[14],S[13],S[11])
        assert M[8]==S[8]+q*q/2 and M[7]==S[7]
        assert M[6]==S[6]+q*q*(x/2-a) and M[5]==S[5]+q*q*(y/2-b)
        assert M[3]==S[3]+q*N[7]+N[10]*N[9]-x*q*N[9]-y*q*N[10]+(2*x*y-z)*q*q/2
        D=[x-2*a,y-2*b,z-2*a*y-2*b*x+6*a*b]
        m=M[12]-a*p
        H6=M[10]-b*f-p*m; H5=M[9]-a*g-f*m
        H3=M[7]-g*m-a*H5-b*H6
        assert all(N[i]-q*u-j*v==(j-q*nu)*(H[i]-v)
                   for i,u,v in zip([6,5,3],[H6,H5,H3],D))
        for Ybc in [(T+w*H+n)*(K*(H+e)+T+X**2)+H,
                    (H+n)*(K*(T+w*H+e)+X)+2*T]:
            S=sqrt_head(Ybc)
            assert C==5*A*B/2-S[13]*A-S[14]*B+2*S[11]/3
        num+=1
    assert num>=32
    print('rational original A/B/C checks',num)
if __name__=='__main__':
    rescale();check_det()
    if '--cross' in sys.argv: cross()
    print('J44BO OK')
