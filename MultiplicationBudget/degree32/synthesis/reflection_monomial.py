"""First reflection, monomial initial equations. Exact axis eliminations over Q.
All polynomials in physical X are lists in ascending order. x denotes alpha.
"""
from quarter_jet import add,mul,scale,div
from flint import fmpq_mpoly_ctx
from sympy import Poly, symbols, gcd, resultant, sympify
ctx=fmpq_mpoly_ctx.get(('a','b','d','f','g','x','t','u','c'))
a,b,d,f,g,x,t,u,c=ctx.gens()
Z=ctx.constant(0);O=ctx.constant(1)
def minus(P,Q):return add(P,scale(Q,-1))
def quo(A,B):return div(A,B)[0]
def rem(A,B):return div(A,B)[1]
def show(F):
    return sympify(str(F).replace('^','**'))
Y=[Z]*32+[O]
def build():
    T=[Z,Z,Z,Z,Z,Z,Z,-2*a*b,d,b,a,Z,O]
    V=quo(Y,mul(T,T));W=quo(T,V);L=rem(T,V)
    T[6]=(f-L[6])/3
    V=quo(Y,mul(T,T));W=quo(T,V);L=rem(T,V)
    T[5]=(g-L[5])/3
    V=quo(Y,mul(T,T));W=quo(T,V);L=rem(T,V)
    A=V[6];B=V[5];C=V[4];k=W[2];l=W[1]
    U=[Z,B-l,A-k,Z,O]
    h=V[3]-A*l-B*k+2*k*l
    assert (A,B,k,l,h)==(-2*a,-2*b,3*a,3*b,40*a*b)
    assert L[5:]==[g,f,Z]
    P=quo(minus(Y,mul(V,mul(T,T))),T)
    T[3]=(P[11]-x*h)/2;T[2]=P[10]/2;T[1]=(P[9]-A*P[11])/2
    L=rem(T,V);P=quo(minus(Y,mul(V,mul(T,T))),T)
    assert P[10]==0 and P[9]==A*P[11] and P[11]==x*h
    # shift
    D=add(T,scale(W,t),[c,x*g/2,x*f/2])
    Vs=quo(Y,mul(D,D))
    assert Vs==add(V,[-2*t])
    C8=minus(Vs,add(scale(U,x),[u-2*t]))
    Q,R=div(Y,D)
    Dp,S=div(Q,C8)
    assert Dp[8]==D[8]+x
    H=minus(minus(Dp,D),scale(C8,x))
    assert all(not H[i] for i in [11,10,9,8,7,6,5])
    def pi(Y0,i):return Y0[i]-Y0[8]*(C8+[Z]*3)[i]
    assert H[3]==0
    return T,V,W,L,P,D,C8,Q,Dp,S,[pi(R,i) for i in (11,10,9,7,6,5,3)]

def rows():
    T,V,W,L,P,D,C8,Q,Dp,S,R = build()
    A,B,k,l = V[6],V[5],W[2],W[1]
    h = 40*a*b
    J0 = L[3]-k*g-l*f
    N7 = V[4]*P[11]-P[7]
    assert S[7] == x*J0-N7
    assert [S[i].derivative(7) for i in (7,6,5,3)] == [Z,f,g,L[3]-P[11]]
    s6 = g*S[6]-f*S[5]
    s3 = g*S[3]-(L[3]-P[11])*S[5]
    r11,r10,r9,r7,r6,r5,r3 = R
    r9p = r9-A*r11
    r7p = r7-A*r9p-B*r10-V[4]*r11
    assert [q.derivative(8) for q in (r9p,r11,r10,r7p)] == [x*g,-x*h,x*f,N7]
    p11 = g*r11+h*r9p
    p10 = g*r10-f*r9p
    p7 = g*r7p-J0*r9p+g*c*S[7]
    out = [S[7],s6,s3,p11,p10,p7]
    assert all(eq.derivative(8)==0 and eq.derivative(7)==0 for eq in out)
    assert all(eq.derivative(6)==0 for eq in out[:3])
    return out


F,G,X,T0,D0,H,Z0 = symbols('f g x t d H Z')


def group(expr, power, residue):
    """Replace g**power by H after removing exactly g**residue."""
    terms = Poly(expr, G).terms()
    assert all(i >= residue and (i-residue) % power == 0 for (i,),_ in terms)
    return sum(co*H**((i-residue)//power) for (i,),co in terms)


def b_zero(eqs):
    assert eqs[0].subs({0:1,1:0}) == 2*f*g/3
    cut = [show(p.subs({0:1,1:0,3:0})) for p in eqs[1:]]
    s6,s3,p11,p10,p7 = [group(q,2,i) for q,i in zip(cut,(1,2,2,1,2))]
    g2 = 360*D0**3-900*D0**2-108*D0+30
    assert (g2-H-27*p11).expand() == 0
    a6,a3,b10,b7 = [p.subs(H,g2).expand() for p in (s6,s3,p10,p7)]
    v = Poly(resultant(a6,a3,X),D0,domain='QQ')
    w = Poly(resultant(a3,resultant(b10,b7,T0),X),D0,domain='QQ')
    assert (v.degree(),w.degree()) == (6,20) and gcd(v,w).is_one
    print('b=0: degrees 6,20; gcd 1')


def a_zero(eqs):
    assert eqs[0].subs({0:0,1:1}) == -40*d+2*f*g/3-20*x
    cut = [show(p.subs({0:0,1:1})).subs(
        {D0:G*(F/60-Z0/2),X:G*Z0,T0:T0*G**2}) for p in eqs[1:]]
    reduced = [group(p,3,Poly(p,G).degree()%3) for p in cut]
    s6,s3,p11,p10,p7 = reduced
    M = 5*F**2-40*F+66
    n = (60*F**2+3900*F-9000)*Z0**2-F**4+18*F**3-90*F**2+600
    q = -5400*Z0**3+(360*F-5850)*Z0**2+2*F**3-27*F**2+90*F
    pi = 3*s6-s3
    assert (135*pi-q*H+900*M).expand() == 0
    assert (90*(F*s3-(3*F-20)*s6)-H*n).expand() == 0

    def necessary(p):
        row = resultant(p,p11,T0)
        return Poly(resultant(n,resultant(row,pi,H),Z0),F,domain='QQ')
    v,w = necessary(p10),necessary(p7)
    assert (v.degree(),w.degree()) == (36,44)
    assert gcd(v,w).monic() == Poly(M**2/25,F,domain='QQ')
    assert gcd(Poly(resultant(n,q,Z0),F,domain='QQ'),Poly(M,F,domain='QQ')).is_one
    print('a=0: degrees 36,44; monic gcd M^2/25; final gcd 1')


def ninth_axis():
    # a=0,b=1,g=0. No division by d or alpha, even when they vanish.
    T,V,W,L,P,D,C8,Q,Dp,S,R = build()
    def cut(poly):
        return show(poly.subs({0:0,1:1,4:0})).subs(X,-2*D0).expand()

    assert S[7].subs({0:0,1:1,4:0}) == -40*d-20*x
    m = 5*F**2-40*F+66
    assert (3*cut(S[5])+48*D0**3-m).expand()==0
    assert (3*cut(f*S[3]-(L[3]-P[11])*S[6])-(8*D0**2)*(F**2+65*F-150)).expand()==0
    u0 = 360*D0**3*F-5400*D0**3+1080*D0*T0-5*F**3+60*F**2-198*F+108
    v0 = -96*D0**5+120*D0**3*T0+6*D0**2*F**2-300*D0**2*F+186*D0**2-m*T0
    assert (27*cut(R[0])-u0).expand()==0
    assert (3*cut(R[2]+2*a*R[0])-v0).expand()==0
    assert gcd(m,u0.subs(D0,0))==1
    res = resultant(u0,v0,T0)
    assert gcd(resultant(res,48*D0**3-m,D0),F**2+65*F-150)==1
    print('a=g=0: both gcd checks 1')


if __name__ == '__main__':
    eqs = rows()
    b_zero(eqs)
    a_zero(eqs)
    ninth_axis()
