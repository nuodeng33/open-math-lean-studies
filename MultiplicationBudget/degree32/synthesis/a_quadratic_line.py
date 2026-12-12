"""Bounded A shifts at a vanishing physical K. Exact initial forms over Q."""
from itertools import combinations
import sympy as sy
from a_uniform_axis import E,V,v,U,W,G,r,q,J,o,sub

ke=[sub(pp,{0:o,6:o,5:(v[20]-q)/4,18:J+3*v[20]*v[21]/4,
            **{j:r*v[j] for j in range(22,34)}}) for pp in E]
cut0={35:0,38:0,40:0,**{j:0 for j in range(7,34)}}
k0=[pp.subs(cut0) for pp in ke]
u,w,l,g,R,Q,S,t=sy.symbols("u w l g r q s t")
odd={2,34,38,40,*range(8,21,2)}


def poly(pp):
    assert all(not h or i in (1,2,3,4,34,38,20) for mm in pp.monoms() for i,h in enumerate(mm))
    return sum(sy.Rational(str(cc))*u**m[1]*w**m[2]*l**m[3]*g**m[4]*R**m[34]*Q**m[38]*S**m[20]
               for m,cc in pp.to_dict().items())


def linear(pp):
    assert not pp.subs({j:0 for j in odd})
    cut={35:0,40:0,**{j:0 for j in (*range(7,20),*range(21,34))}}
    return poly(V.from_dict({mm:c for mm,c in pp.subs(cut).to_dict().items()
                             if sum(mm[j] for j in odd)==1}))


def pole():
    p=v[21]-4
    combo=[G*ke[3]+2*ke[4]+ke[5],ke[5]+G*(q*ke[1]-p*ke[2])]
    assert all(pp.degrees()[4]==1 for pp in combo)
    assert ke[1].derivative(4)==2*U and ke[2].derivative(4)==2*W
    src=[ke[0],ke[3].derivative(4),*[pp.derivative(4) for pp in combo]]
    for pp in src:
        assert pp.subs({1:0,2:0,**cut0}).degrees()[34]<=1
    mat=sy.Matrix([linear(pp).subs({u:0,w:0}) for pp in src]).jacobian([R,Q,S])
    p1,p2=[sy.expand(mat[[0,1,j],:].det()) for j in (2,3)]
    assert 2*p1==42*l**4-74*l**3+42*l**2-6*l-1
    assert -2*p2==36*l**4-60*l**3+20*l**2+6*l-3
    assert sy.gcd(p1,p2)==1
    print("Two polar minors are coprime.")


def finite():
    for j in (w,R):
        gb=sy.groebner([poly(pp) for pp in k0]+[t*j-1],t,u,w,g,R,l,order="grevlex",domain=sy.QQ)
        assert list(gb)==[1]
    f=poly(k0[1]).subs(w,0)
    b=2*l+u-1
    assert sy.expand(f-b*(-2*l**2+4*l+u-1)-2*u*g)==0
    mat=sy.Matrix([linear(ke[i]) for i in (0,2,3,4,5,6)]).jacobian([w,R,Q,S])
    def minors(matrix):
        return [matrix[list(idx),:].det(method='domain-ge') for idx in combinations(range(6),4)]
    gb=sy.groebner([f.subs(u,0),*minors(mat.subs(u,0))],g,l,domain=sy.QQ)
    assert list(gb)==[g**2,l-sy.S(1)/2]
    gp=sy.solve(f,g)[0]
    assert sy.cancel(f.subs(g,gp))==0
    assert sy.factor(sy.gcd_list(minors(mat.subs(g,gp).subs(u,-1))))==8*(l-1)**7
    mm=mat.subs(g,gp)
    for i,div in enumerate([u**2,u,u,b,b,b]):
        mm[i,:]=mm[i,:].applyfunc(lambda z:sy.cancel(z*u**2/div))
        assert all(sy.denom(z).is_Integer for z in mm[i,:])
    ps=[]
    for idx in [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4)]:
        pol=sy.cancel(mm[list(idx),:].det(method='domain-ge')/u/(b if idx[2]==2 else 1))
        assert sy.denom(pol).is_Integer
        ps.append(pol)
    resultant=sy.gcd_list([sy.resultant(ps[0],z,l) for z in ps[1:]])
    assert sy.Poly(resultant,u).monic()==sy.Poly(u**19*(u+1)**50,u,domain=sy.QQ)
    line=mat.subs({g:0,u:1-2*l})
    assert sy.factor(line[:2,:2].det())==2*(l-1)**3
    assert all(
        not sy.expand(z) for z in line*sy.Matrix([((2*l-3)*Q+S)/4,(1-l)*Q,Q,S]))
    print("Initial axes excluded, degree-69 gcd and the rank-two kernel checked.")


if __name__=='__main__':
    pole()
    finite()
