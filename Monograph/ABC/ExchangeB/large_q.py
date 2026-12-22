"""Rational polynomial checks for LARGE_Q.zh.md. Run in the same folder
as bounded_zero.py with python-flint. Names m, Z, lam, s, f denote the
scalars of equations D1-D7. This checks identities before taking residues.
"""
import bounded_zero as bz
from bounded_zero import K,plus,mul,div,shift,neg,sc,proj
from bounded_zero import A,B,chi,k,l,h,u,v,w,c4,c2,c1,c0,r6,r5,r4,r3,r2,r1,r0
from bounded_zero import C,L,R,M,K0,z,one,a
from bounded_zero import d0 as s,b as m,q as Z,t as lam,p0 as f
G=plus(C,neg(mul(K0,L)),[z,z,z,-h])[:5]
H0=(G[4]-a)/2
H=plus(sc(one/2,K0),[H0])
W=[z,(a*K0[1]+2*l*H0-G[1]+r5)/2,(a*K0[2]+2*k*H0-G[2]+r6)/2]
D=plus(sc(2,mul(M,H)),neg(mul(C,C)),sc(-2,mul(C,W)))

U=[z,bz.u1,bz.u2]
eps=bz.Q
Wh=plus(W,sc(eps,U))
T=plus(sc(s,L),Wh)
b=m/2+a*s
j=r3-l*r6-k*r5
g=[z,r5,r6]
P=plus(sc(s**2,L),sc(m,K0),sc(Z/4,plus(L,sc(-2,K0))),
       sc(2*s,plus(Wh,neg(g))),[f])
HPS=plus(H,[s])
coeff=plus(sc(Z,mul(HPS,HPS)),D,sc(2*s,R),neg(mul(T,T)),sc(-2*b,T),
           sc(-m,C),mul(plus(L,[a+lam]),P),div(mul(R,P),C)[0])
check=bz.check


def circle(d,e):
    return d[1]*e[2]+d[2]*e[1]


def psi(U):
    return U[2]-l*U[0]-k*U[1]


def support(x):
    idx=[bz.names.index(n) for n in ('d0','b','q','t','P0')]
    return {tuple(t[i] for i in idx) for t in x.to_dict()}


def prefix():
    check(G[3]==0, "G")
    check((D[11],D[10],D[9],D[7])==(-h,0,-A*h,j-c4*h), "D")
    CD=mul(C,D)
    check(not any(CD[20:]), "D1 bound")
    check([CD[i] for i in (19,18,17,15)]==[-h,0,-2*A*h,j-(2*c4+A*A)*h], "D1")
    base=mul(C,M,M)
    check(h==5*u*v/8+base[27]/3-7*base[30]*base[29]/24, "high identity")
    print("D1 and the exact nonzero product test verified")


def quotient():
    base={(0,0,0,0,0)}
    check(all(support(coeff[i]) <= base for i in (8,6,5)), "D3")
    check(support(coeff[3]-Z*u*v/2+m*h-2*s*j) <= base, "D5 first")
    expected=f-(m-Z)*s+lam*P[4]
    check(support(coeff[4]-expected) <= base|{(0,1,0,0,0),(0,0,1,0,0),
          (1,0,0,0,0),(2,0,0,0,0)}, "P0")
    for i,di in [(2,u),(1,v)]:
        g0=coeff[i]-L[i]*coeff[4]
        e=s**2*g[i]+m*(W[i]-eps*U[i])-(Z*s+lam*m)*di
        check(support(g0-e)<=base|{(0,0,1,0,0),(1,0,0,0,0),(1,0,0,1,0),(0,0,1,1,0)},
              ("D4",i))
    out=div(mul(R,P),C)[1][7]
    check(out==(s*s+Z/4)*(u*r5+v*r6)+P[4]*j+2*s*circle(plus(Wh,neg(g)),g), "D5 second")
    print("D3, D4, D5 verified with independent positive-weight perturbations")


def lower():
    p=bz.p
    delta=[z,bz.y,bz.x]
    xi=Z/2+lam*s
    beta=plus(sc(-Z/2,[z,v,u]),sc(lam,Wh))
    out=proj(mul(plus(sc(Z/2,K0),sc(lam,T)),plus(sc(p,L),delta)))
    for n,i in enumerate((2,1)):
        check(out[n]==xi*delta[i]+lam*p*(s*(u,v)[n]+Wh[i]), ("D6",i))
    check(psi(out)==-xi*p*h+circle(beta,delta), "D7")
    check(psi(proj(mul(L,[r0,r1,r2,z,r4])))==-h*r4, "last coordinate")
    print("D6, D7 verified including the sign of the residual functional")


if __name__=="__main__":
    prefix()
    quotient()
    lower()
