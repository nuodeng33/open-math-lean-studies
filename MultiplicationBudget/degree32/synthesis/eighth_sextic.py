"""Six unramified poles of H over the third sign with bounded D,D1,D2."""
from quarter_inverse import Jet
from fractions import Fraction as F
from sympy import symbols,Poly,factor,expand
r=symbols("r")
def sextic(a,b,c,u,v,h,I,J):
    S=3*r**2-2*a*r+b
    B=c-r*(b-r*(a-r))
    N=h+u*r**2-v*r
    Y=sum(t*(-r)**i for i,t in enumerate(I))
    dY=sum(i*t*(-r)**(i-1) for i,t in enumerate(I) if i)
    T=sum(t*(-r)**i for i,t in enumerate(J))
    X=F(I[3],4)
    return Poly(expand(S**2*T-N*S*dY+N*X*S**2-(Y-B*X)*((v-2*u*r)*S-2*N*(a-3*r))),r)

def residue(A,B,C,U,V,H,I,J,R,pp,tt):
    Y0=list(map(F,[7,0,C,0,B,0,A,0,1]))
    Y1=list(map(F,[13,0,H,0,V,0,U,0]))
    Y2=[F(x) for v in I for x in (0,v)]
    Y3=[F(x) for v in J for x in (0,v)]+[F(0)]
    D=list(map(F,[tt,R,pp,1]))
    Jt=Jet([Y0,Y1,Y2,Y3],D)
    m=0;n=F(3*I[3],8)
    def diff(m,n):
        x,D1,Q1,_=Jt.direction(Y1,m)
        y,D2,Q2,_=Jt.direction(Y2,n)
        h=(Y3[6]-4*(x*n+y*m)+4*x*y-2*m*n)/3
        sigma=x*n+y*m-2*x*y
        from quarter_jet import add,at,mul,scale,div
        from quarter_inverse import sub
        base=sub(Y3,add(mul(D1,Q2),mul(D2,Q1),mul(Jt.Q,[0,h+sigma]),[Jt.b*h]))
        _,R=div(base,Jt.D)
        w=R[1]/Jt.N[0][1]
        Q3,RR=div(sub(base,scale(Jt.Q,w)),Jt.D)
        return RR[0],RR[2],w-D1[1]*(n-y),D1[1],Q3[2],w
    return diff(m,n)


def witness():
    P=101
    par=(17,74,99,49,546,1162,[1,4,8,16],[-104298,3,7])
    L=sextic(*par)
    assert L.degree()==6 and L.eval(3)==0 and L.diff().eval(3)!=0
    def mod(x):
        return int(x.numerator)*pow(int(x.denominator),-1,P**2)%P**2
    U=residue(*par,3,0,0)
    assert U==(0,0,0,35,-497,70)
    V=residue(*par,3,P,0)
    W=residue(*par,3,0,P)
    cols=[]
    for vals in (V,W):
        d=[mod(b-a) for a,b in zip(U,vals)]
        assert all(e%P==0 for e in d)
        cols.append([e//P for e in d[:2]])
    assert cols==[[43,20],[59,13]] and (43*13-59*20)%P==86
    assert (49-2*35)*6+35*4+70-(-497)==581
    print("Simple sextic point r=3; mixed minor 86 mod 101, mixed scale 581.")

def leading():
    import quarter_slots as q
    U,V,W=symbols('U V W')
    b1,b2,n1,n2,t1,f1=symbols('b1 b2 n1 n2 c1 f1')
    m,n,x,y=q.m,q.n,q.x,q.y
    h=(W-4*(x*n+y*m)+4*x*y-2*m*n)/3
    chi=h+2*m*n-3*m*y-3*n*x+4*x*y
    xi=-h+2*m*n-4*m*y-4*n*x+8*x*y
    rep={x:U-2*m,y:V-2*n}
    assert expand(chi.subs(rep)-(W/3-7*U*V/24)-(5*m-15*U/8)*(8*n-3*V))==0
    assert expand(xi.subs(rep).subs(n,3*V/8)+m*V-(2*U*V-W)/3)==0
    assert expand(-q.Mix.nth(2).diff(q.c).subs(q.h,h)-chi)==0
    assert expand(q.Mix.nth(0).diff(q.k).diff(q.c).subs(q.h,h)-chi)==0
    assert expand(q.Mix.nth(0).coeff(q.c,3).subs(q.h,h)-xi)==0
    cut={m:0,x:0,q.A:0,q.p:0,q.H:0,q.h:0,f1:0,n2:0,b2:0,t1:0}
    j=b1-n1
    assert expand(q.Mix.nth(2).subs(cut)-(j*n+n1*y+q.w))==0
    assert expand(q.Mix.nth(1).subs(cut)-q.c*(q.w-n1*(n-y)))==0
    assert expand(q.Mix.nth(0).diff(q.k).subs(cut)-(q.w-j*(n-y)))==0
    assert expand(q.Mix.nth(0).coeff(q.c,2).subs(cut)-(n1-2*j)*(n-2*y))==0
    assert expand(q.F1.coeff(q.c,2).subs(cut)-(n1-2*j))==0
    assert expand(q.F2.coeff(q.c,2).subs(cut))==0
    print("Mixed leading identities and all required vanishing coefficients checked.")

if __name__=='__main__':
    leading()
    witness()
