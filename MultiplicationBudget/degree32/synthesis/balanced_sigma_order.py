"""The upper u-face at b=0 from an exact truncated second resultant."""
from itertools import combinations

from flint import fmpq_mpoly_ctx

from balanced_unit_sigma_axes import axes


def eliminated_rows():
    _, quadratic, cubic, rows, mixed, cross = axes(None)
    ring=fmpq_mpoly_ctx.get(("q","s","u","b","a","x"))
    q,s,u,b,a,x=ring.gens()
    def copy(g):
        return ring.from_dict({(k[0],k[3],k[4],k[2],k[5],k[6]):c for k,c in g.to_dict().items()})
    quadratic=copy(quadratic)
    cubic=copy(cubic)
    cubic=cubic/cubic.leading_coefficient()
    normal=lambda g:(g%quadratic)%cubic
    linear=normal(copy(cross))
    den=linear.derivative(4)
    num=-linear.subs({4:0})
    assert linear.degrees()[4]==1 and den.degrees()[5]==0
    def remove_a(g):
        g=normal(copy(g))
        k=g.degrees()[4]
        h=ring.constant(0)
        for i in range(k+1):
            coefficient=ring.from_dict({e[:4]+(0,)+e[5:]:c for e,c in g.to_dict().items() if e[4]==i})
            h+=normal(coefficient*normal(num**i)*normal(den**(k-i)))
        return h
    return quadratic,cubic,remove_a(mixed),remove_a(rows[3])


def upper_norm():
    quadratic,cubic,f,g=eliminated_rows()
    p=8101
    ring=fmpq_mpoly_ctx.get(("Q","S","X","T","b"))
    Q,S,X,T,b=ring.gens()
    zero,one=ring.constant(0),ring.constant(1)
    precision=T**7

    def scaled(h,degree):
        terms={}
        for k,c in h.to_dict().items():
            power=degree-sum(k[:3])-k[5]
            assert power>=0 and not k[4] and int(c.denominator)%p
            if power<7:
                terms[k[0],k[1],k[5],power,k[3]]=c
        return ring.from_dict(terms)
    E,H=scaled(quadratic,2),scaled(cubic,3)
    reduce=lambda h:(((h%precision)%E)%H)%precision

    def determinant(matrix):
        partial={0:one}
        for i,row in enumerate(matrix):
            store={}
            for cols in combinations(range(len(matrix)),i+1):
                mask=sum(1<<j for j in cols)
                store[mask]=sum(((-1)**(i+k)*reduce(partial[mask^(1<<j)]*row[j])
                                 for k,j in enumerate(cols) if row[j] and partial[mask^(1<<j)]),zero)
            partial=store
        return partial[(1<<len(matrix))-1]

    F,G=scaled(f,19),scaled(g,38)
    assert F.degrees()[2]==3 and G.degrees()[2]==6
    def coeff(H,k,i):
        return ring.from_dict({e[:k]+(0,)+e[k+1:]:c for e,c in H.to_dict().items() if e[k]==i})
    matrix=[[zero]*9 for _ in range(9)]
    for i in range(6):matrix[i][i:i+4]=[coeff(F,2,j) for j in range(4)]
    for i in range(3):matrix[6+i][i:i+7]=[coeff(G,2,j) for j in range(7)]
    r=determinant(matrix)
    pair=reduce(r.subs({0:0})**2+E.subs({0:0})*r.derivative(0)**2)
    cols=[reduce(pair*S**i) for i in range(3)]
    norm=determinant([[coeff(col,1,i) for col in cols] for i in range(3)])
    assert {e[3] for e in norm.to_dict()}=={6} and norm.degrees()[4]==4
    lead=norm.to_dict()[(0,0,0,6,0)]
    assert int(lead.numerator)*pow(int(lead.denominator),-1,p)%p==437
    print("The raw second norm starts with T^6 P(b); deg P=4, P(0) mod 8101 = 437.")


if __name__=="__main__":
    upper_norm()
