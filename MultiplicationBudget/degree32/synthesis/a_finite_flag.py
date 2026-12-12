"""Exact identities for the A exchange norm with integral normalized flag.
Run with python -B a_finite_flag.py. No specialization and no solver.
"""
import sympy as s

p,q,H,x,y,u,v = s.symbols("p q H x y u v")
d,f = 3*p/4+x, 3*q/4+y
a,b = p/2+u, q/2+v
k,l = p-d,q-f
z = 3*(p*q-H)/4
g = z-d*l-f*k
chi = g-a*f-b*d+2*a*b
hp = chi-a*(f-b)-b*(d-a)+2*(d-a)*(f-b)
hl = chi-a*l-b*k+2*k*l
h2 = g-2*d*l-2*f*k+6*k*l
V = s.symbols("S0:17")
S = list(V[:11])+[z,V[12],q,p,0,1]
P2,P3 = s.symbols("P2 P3")
r,e2,e1 = s.symbols("r e2 e1")


def cf(poly,j):
    return poly[j] if 0 <= j < len(poly) else 0


def mul(P,Q):
    return [sum(cf(P,i-j)*c for j,c in enumerate(Q)) for i in range(len(P)+len(Q)-1)]


def div(P,N=S):
    v = [s.S.Zero]*(len(P)-len(N)+1)
    for j in reversed(range(len(v))):
        v[j] = s.expand(P[j+len(N)-1]-sum(cf(N,j+len(N)-1-i)*v[i] for i in range(j+1,len(v))))
    return v


def diff(P,Q):
    return [cf(P,j)-cf(Q,j) for j in range(max(len(P),len(Q)))]


def res(P,N=S):
    return s.expand(cf(P,len(N)-2)-cf(mul(div(P,N),N),len(N)-2))


def scale(c,P):
    return [c*q0 for q0 in P]


def check(got,want):
    assert len(got)==len(want)
    for lhs,rhs in zip(got,want):
        assert s.expand(lhs-rhs)==0, s.factor(lhs-rhs)


C = [0,0,0,chi,0,b,a,0,1]
L = [0,l,k,0,1]
T = [0,0,0,0,0,0,0,g,0,f,d,0,1]
# Recover the three lower coordinates of the canonical T by triangular rows.
for power,vv in [(10,P2),(9,P3),(7,b*P2+a*P3)]:
    T[power-4]=s.expand(S[power]-cf(mul(T,L),power)-(S[12]-k*d)*T[power]-vv)
T2 = mul(T,T)
H8 = div(T2)
D4 = div(mul(T,C))
B = res(S,mul(L,L))
nu = [u-2*x,v-2*y]


def upper(P):
    i,j,h = [s.expand(cf(P,n)-cf(P,12)*T[n]) for n in (10,9,7)]
    return [i,j,s.expand(h-b*i-a*j)]


def lower(P):
    w = diff(P,scale(cf(P,12),T))
    i,j,h = [s.expand(cf(w,n)-cf(w,8)*C[n]) for n in (6,5,3)]
    return [i,j,s.expand(h-l*i-k*j)]


def prefix():
    check([hp,hl,h2],
          [6*u*v-4*(u*y+v*x)+4*x*y-3*H/4,
           2*u*v+4*x*y-3*H/4,12*x*y-3*H/4])
    check(upper(diff(S,mul(T,L))),[P2,P3,0])
    check(upper(mul(C,L)),[*nu,0])
    check(upper(mul(C,[0,e1,e2])),[e2,e1,0])
    check(upper(mul(H8,D4))[:2],[2*x+u,2*y+v])
    check(lower(H8),[2*x-u,2*y-v,h2-hl])
    P = diff(scale(r,L),[0,-e1,-e2])
    check(lower(mul(P,P)),[-(2*x+u)*r**2+2*r*e2,-(2*y+v)*r**2+2*r*e1,-hl*r**2+2*e1*e2])
    check([res(mul(T,C)),res(S,mul(mul(L,L),L))],[hl,h2])
    print("A: flag identities, projections and square tails over QQ verified.")


def small():
    test=upper(diff(mul(C,C),S))[2].subs({u:0,v:0,H:16*x*y/3})
    check([test],[(16*V[10]*q-12*V[12]*p*q-64*V[12]*x*y-32*V[7]+
                   16*V[9]*p+p**3*q+48*p**2*x*y-4*q**3)/32])
    print("Small K: the residual independent of the free coordinates has S7 slope -1.")


def large():
    G=diff(scale(4,mul(T,[0,y,x])),diff(mul(H8,H8),S))
    J0=res(T2)
    check([lower(mul(D4,D4))[0],lower(mul(D4,D4))[1]],[2*x+u,2*y+v])
    t,w,Z0,R=s.symbols('t w Z0 R')
    def ev(poly):
        return s.expand(poly.subs({H:16*x*y,u:t*x,v:t*y,P2:(t-2)*w*x,P3:(t-2)*w*y}))
    a0=ev(J0+2*Z0*hl)
    check([ev(J0-B).subs(t,-2)],[0])
    sextic=s.Poly(s.cancel(B.subs(y,H/(16*x))*x**3),x)
    assert sextic.degree()==6
    check([sextic.LC(),sextic.nth(0),sextic.as_expr().diff(V[7])],
          [-q,H**3/1024,x**3])
    HH=upper(G)
    HD=upper(mul(H8,D4))
    a1,a2,a3=[ev(aa-4*Z0*bb+4*Z0*xx+8*R*(Z0*nn-pp)) for
              aa,bb,xx,nn,pp in zip(HH,HD,[x,y,0],[*nu,0],[P2,P3,0])]
    vec=s.Matrix([a0,a1,a3])
    mat=vec.jacobian([V[7],Z0,w])
    assert not set([V[7],Z0,w]).intersection(mat.free_symbols)
    check([mat.det()],[48*x*x*y*(t-2)*(4*R*t-8*R-t)])
    cross=s.expand(y*a1-x*a2)
    assert not set([V[7],Z0,w,t,R]).intersection(cross.free_symbols)
    check([s.diff(cross,V[10])],[-y])
    lhs=2*R**2+R-s.S(1)/4
    rhs=R**2-R+s.S(1)/8
    cubic=384*R**3-168*R**2+24*R-1
    check([4*(lhs**2-4*rhs**2)-rhs],[cubic/8])
    for bad in [rhs,lhs+2*rhs,lhs-2*rhs,(1-4*R)*lhs-8*R*rhs]:
        assert s.gcd(bad,cubic)==1
    print("Large K: cubic and sextic, skew projection, three-row determinant verified.")


if __name__=="__main__":
    prefix()
    small()
    large()
