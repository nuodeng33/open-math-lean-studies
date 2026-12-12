"""A norm, linear head and physical K pole: four-column rank and polar limit."""
from functools import reduce
from itertools import combinations
import sympy as s
from a_uniform_axis import E,sub,v,eps,U,W,L,G,p,J,delta,o,zz,lowest


def scaled(pp):
    # epsilon=1/sqrt(K), alpha=1/epsilon^3 and delta=1.
    return sub(pp,{5:o,35:o,**{jj:eps**3*v[jj] for jj in range(22,35)}})


def linearize(pp):
    return sub(scaled(pp),{6:(v[21]-p)/4,18:J+3*v[20]*v[21]/4})


rows=[linearize(pp) for pp in E]
combo=G*rows[3]+2*rows[4]+rows[5]
wt1={0:1,1:1,37:1,40:1}
wt2={0:1,1:1,2:1,3:1}


def edge(pp,h1=1,h2=1):
    def dot(mm,d):
        return sum(mm[j]*k0 for j,k0 in d.items())
    assert lowest(pp,wt1)[0]>=h1 and lowest(pp,wt2)[0]>=h2
    y0=pp.context().from_dict({mm:c0 for mm,c0 in pp.to_dict().items()
                             if dot(mm,wt1)==h1 and dot(mm,wt2)==h2})
    return y0.subs({j:0 for j in range(7,35)})


def check():
    assert edge(rows[0],1,0)==(3*p-J)/4
    assert edge(rows[2],0,1)==2*W*G-W-3*L
    assert rows[0].degrees()[4]==0 and rows[2].degrees()[4]==1
    assert rows[1].degrees()[4]==rows[3].degrees()[4]==combo.degrees()[4]==1
    for pp,want in [(rows[1],2*U),(rows[3],4*eps-6*L*p+2*L*J),
                    (combo,9*eps+9*U-9*W*p/4-12*L*p+2*L*J)]:
        assert edge(pp).derivative(4)==want
    x,Z,Q,P=s.symbols('x Z Q P')
    def image(pp):
        return sum(s.Rational(str(cc))*Z**mm[0]*Q**mm[1]*x**mm[4]*
                   ((2*x-1)/3)**mm[3]*P**(mm[37]+mm[40])*3**mm[40]
                   for mm,cc in pp.to_dict().items())
    data=[s.expand(image(edge(rows[j]))) for j in (1,3,4,5,7)]
    expected=[(2*P*x-P+8*Q*x-4*Q-6*Z)/4,
              -(16*P*x-5*P-12*Q-16*Z*x-20*Z)/4,
              -(8*P*x**2+4*P*x-P+32*Q*x**2-32*Q*x+4*Q+16*Z*x**2-16*Z*x+2*Z)/8,
              x*(P+4*Q)*(4*x-1)/2,
              -(8*P*x**2-2*P*x+P+32*Q*x**2-8*Q*x+64*Z*x**2-16*Z*x)/4]
    assert data==[s.expand(z0) for z0 in expected]
    mat=s.Matrix(data).jacobian([Z,Q,P])
    assert reduce(s.gcd,[mat[list(ids),:].det() for ids in combinations(range(5),3)])==1
    print("Two filtrations checked, all maximal minors coprime, polar rows triangular.")


if __name__=="__main__":
    check()
