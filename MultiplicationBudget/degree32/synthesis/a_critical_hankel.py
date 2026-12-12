"""The small-K Hankel pole at infinity of the cubic pencil, with its true orientation."""
import sympy as sp
from a_shift_high import ctx,K,u,w,l,g,a,b,S,R,ee,zero,residue


def check():
    ar=list(ctx.gens())
    ar[1:5]=[K*u,K*w,K*l,K*K*g]
    sc=[f.compose(*ar) for f in ee]
    weights=[1,2,2,2,3,3,2]
    for f,n in zip(sc,weights):
        assert not f%K**n
    zs=[(f//K**n).subs({0:0}) for f,n in zip(sc,weights)]
    y=R[14]
    tau=R[15]
    assert [f.derivative(22) for f in sc]==[0]*6+[2*K**4*u]
    M=[residue([zero]*j+R,S) for j in range(8)]
    def F(i):
        return l*M[i]+b*M[i+1]+a*M[i+2]+M[i+4]
    assert zs[0]==F(0) and zs[1]==F(1)
    assert zs[2]+(a-S[14])*zs[0]==F(2)-tau*u
    assert zs[3].derivative(4)==-tau
    assert zs[4]*2==tau*(F(3)-u*y+(S[13]-b)*F(0)+(S[14]-a)*F(1))
    assert zs[5]==u*y*tau-w*tau**2/2
    assert zs[6]==tau**3/4
    print("Small-K Hankel equations verified.")

    m=sp.symbols('m0:8')
    U,W,L,G,B,A,X=sp.symbols('U W L G B A X')
    def f(j):
        return L*m[j]+B*m[j+1]+A*m[j+2]+m[j+4]
    r=m[0]
    z=m[1]
    C=sp.Matrix([f(i) for i in range(3)]).jacobian([L,B,A])
    D=sp.Matrix([f(0),f(1),f(3)-z/r*f(2)]).jacobian([L,B,A])
    assert sp.cancel(sp.diff(D.det(),m[5])-C[:2,:2].det())==0
    # First column is K times d/dK, after scaling the K^2 R3 term.
    # Eliminate the last row off-diagonal entries by the first column.
    # Only the G column of the fourth row is needed for expansion.
    vals=[f(0),f(1),f(2)-r*U,-r*G,r*(f(3)-z*U)/2,U*z*r-W*r*r/2,-X*r**3/2]
    jac=sp.Matrix(vals).jacobian([X,U,W,L,G,B,A])
    assert sp.cancel(jac.det()+r**8*D.det()/8)==0
    print("Seven-by-seven scaled Jacobian leading coefficient = -tau^8 det(D)/8.")



def examples():
    from a_critical_potential import graph,equations,coefficients
    from a_critical_infinity import sextic
    from a_positive_ends import make
    from a_shift_zero import names
    rows=graph()
    phi=equations(rows)
    _,D,_=sextic(phi,coefficients(rows,phi))
    s={names[7+i]:0 for i in range(15)}
    s.update({names[20]:1,names[18]:-sp.Rational(3,4),names[17]:-sp.Rational(19,16),
              names[16]:sp.Rational(5,4),names[14]:-sp.Rational(23,32)})
    p=sp.Symbol('p')
    P=sp.cancel(128*p**3*D.subs(s))
    print(P)
    assert P==p**6+4*p**5-40*p**4+50*p*p-4
    assert [sp.sign(P.subs({p:i})) for i in (-10,-2,-1,0,1,2,10)]==[1,-1,1,-1,1,-1,1]
    m=[1,0,1,0,2,0,0,1]
    C=sp.Matrix([m[i:i+3] for i in range(3)])
    assert C.det()==1 and m[7]-(sp.Matrix([m[3:6]])*C.inv()*sp.Matrix(m[4:7]))[0]==1
    print("Six real roots, e0=h*=1. W=-10.")
    s,r=make(9,9)
    m=[]
    for j in range(6):
        m.append((1 if not j else r[15-j])-sum(s[16-i]*m[j-i] for i in range(2,j+1)))
    D=sp.Matrix([m[:3],m[1:4],[m[3+i]-m[1]*m[2+i] for i in range(3)]])
    assert D.det()>0
    assert 2*(112+148+2+10+11)==566
    print("Hankel sign at F=-20:",sp.sign(D.det()))


if __name__=="__main__":
    check()
    examples()
