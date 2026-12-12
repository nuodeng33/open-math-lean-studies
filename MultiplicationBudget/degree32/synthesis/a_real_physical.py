"""A horizontal conormal: tied axes and exclusion of non-small physical K."""
from itertools import combinations
import sympy as sp
from a_uniform_axis import V,E,o,sub,lowest,scaleaxis,L,p,r,t,delta,J
import a_quadratic_axis as qa

sy=sp.symbols(" ".join(V.names()))


def cv(y):
    return sp.S.Zero+sum(sp.Rational(str(c))*sp.prod(s**k for s,k in zip(sy,m) if k)
                         for m,c in y.to_dict().items())


def ties():
    dwt={0:3,1:1,3:1,4:2,35:2,36:-1}
    lead={ii:lowest(scaleaxis(ii),dwt)[1] for ii in [3,5,7]}
    args={0:-p*(1+3*delta/4),3:o,4:1+delta/2,1:(t*(1+delta/4)-r)/2}
    sys=[sp.factor(cv(sub(lead[ii],args))) for ii in (3,5,7)]
    x=sy[35]
    f=(x**2+30*x+32)*(2*x**3-3*x**2+18*x+48)
    assert not sp.expand(sp.Matrix(sys).jacobian([sy[37],sy[34],sy[36]]).det()+f/16)
    h3=qa.residues(qa.a3,[1,2,3,2,4,4,3])
    vals=[sub(pp,{3:o,4:1+delta/2,2:(J*(1+delta/4)-r)/2}) for pp in h3]
    H,R,Q,X,Z=sy[40],sy[34],sy[38],sy[0],sy[20]
    def val(i):
        return sp.expand(cv(vals[i])).subs(X*H,0)
    det=sp.Matrix([val(i) for i in (3,6)]).jacobian([R,Q]).det()
    assert sp.expand(2*det-3*x**2-5*x-12)==0
    # First remove the independent normalized variable Z=eps*S/D^3.
    tr=sp.Matrix([v.subs(X,0) for v in (val(3),val(5)-4*val(2),val(6))]).jacobian([Q,R,H])
    assert not sp.expand(16*tr.det()-f)
    assert sp.expand(val(2)+X*Z/4+X*R+3*X*Q/4-(1+3*x/4)*Q)==0
    print("Two balanced axis determinants and the two-by-two minor verified.")


def conormal():
    X,a,b,e,U,W,L,G=sp.symbols('X a b e U W L G')
    # e=1/sqrt(K); F/K^(3/2) at S=X^16.
    h=sp.Poly(X**4+a*X**2+b*X,X)
    s=sp.Poly(X**16,X)
    def high(poly):
        return sum(poly.nth(i)*X**i for i in range(3,13) if i!=4)
    d=high(s.quo(h))
    z=high(s.quo(h*h))
    B=s.rem(h*h).nth(7)
    T=s.rem(h**3).nth(11)
    F=e*d-L*z+U*X**6+W*X**5+(T*L-e*B/2+b*U+a*W)*X**3
    sq=sp.Poly(sp.expand(F**2),X)
    assert not sp.expand(sq.nth(19)/(2*e)-3*a*b*e)
    for i,unit,shift in [(2,a,U),(1,b,W)]:
        M=sp.cancel(sq.nth(16+i)/(2*e))
        assert not sp.expand(M.subs(e,0)-shift-3*unit*L)
        Qi=unit*G-unit/2-sq.nth(12+i)/2
        assert not sp.expand(Qi.subs(e,0)-unit*(G-sp.Rational(1,2))-L*(shift+2*unit*L))
    c,k=sp.symbols('c k')
    form=X**12-a*X**10-b*X**9+c*X**8+(a*c-b**2/2)*X**6+b*c*X**5+G*X**4
    mm=X**16+k*(X**8/2-a*X**6-b*X**5+(c+a**2/2)*X**4)
    out=sp.Poly(mm**2-k*form**2,X)
    assert not sp.expand(out.nth(15).subs(a,0)+b**3*k)
    assert not sp.expand(out.nth(14).subs({a:1,b:0})-2*k*(G-c**2-k/2))
    print("Both operand estimates: pole limits and unit-scale coefficients verified.")


def odd_rank():
    cc,kk=sp.symbols("cu ku")
    rows=[sub(ff,{6:o,0:o}) for ff in E]
    cut={2:0,5:0,**{j:0 for j in range(7,35)}}
    trans={sy[35]:kk,sy[1]:3*cc-1,sy[3]:1-cc,sy[4]:cc**2+kk/2}
    def conv(f):
        return sp.factor(cv(f.subs(cut)).subs(trans))
    E1=conv(rows[1])
    JJ=sp.Matrix([[conv(rows[i].derivative(j)) for j in (2,5,20)] for i in (0,2,3,4)])
    assert sp.expand(2*E1-8*cc**3-2*cc**2-6*cc*kk+kk)==0
    for i in (0,2,3,4):
        assert all(m[2]+m[5]+sum(m[8:21:2])+sum(m[22:35])>=1
                   for m in rows[i].monoms())
    ds=[JJ[list(ids),:].det() for ids in combinations(range(4),3)]
    assert list(sp.groebner([*ds,E1,kk*sy[0]-1],sy[0],cc,kk,domain=sp.QQ))==[1]
    print("Quadratic unit head: rank three on the entire necessary E1 curve.")


if __name__=="__main__":
    ties()
    conormal()
    odd_rank()
