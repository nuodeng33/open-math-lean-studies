"""The upper u-face at b=0 from an exact truncated second resultant."""
from itertools import combinations

from flint import fmpq_mpoly_ctx

from balanced_unit_sigma_axes import axes


def eliminated_rows(second=3):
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
    return quadratic,cubic,remove_a(mixed),remove_a(rows[second])


def weighted_norm(row, chart, precision_order):
    """Find the initial coefficients of an integral rank-six resultant.
    The two coefficient chart variables are the small parameter T and an
    unscaled coordinate. Input weights and their changes are in scaled()."""
    quadratic,cubic,f,g=eliminated_rows(row)
    p=8101
    ring=fmpq_mpoly_ctx.get(("Q","S","X","T","b"))
    Q,S,X,T,b=ring.gens()
    zero,one=ring.constant(0),ring.constant(1)
    precision=T**precision_order

    def scaled(h,degree):
        terms={}
        for k,c in h.to_dict().items():
            homogeneous=degree-sum(k[:4])-k[5]
            if chart=="bounded_b":
                power,parameter=homogeneous+k[3],k[3]
            elif chart=="b_pole":
                power,parameter=homogeneous,k[2]
            elif chart=="edge":
                power,parameter=4*homogeneous+k[3],homogeneous
            else:
                raise ValueError("unknown scaling")
            assert min(power,parameter)>=0 and not k[4] and int(c.denominator)%p
            if power<precision_order:
                terms[k[0],k[1],k[5],power,parameter]=c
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

    n,m=f.degrees()[5],g.degrees()[5]
    df,dg=(max(sum(k[:4])+k[5] for k in h.to_dict()) for h in (f,g))
    assert (n,df)==(3,19)
    F,G=scaled(f,df),scaled(g,dg)
    def coeff(H,k,i):
        return ring.from_dict({e[:k]+(0,)+e[k+1:]:c for e,c in H.to_dict().items() if e[k]==i})
    matrix=[[zero]*(n+m) for _ in range(n+m)]
    for i in range(m):matrix[i][i:i+n+1]=[coeff(F,2,j) for j in range(n+1)]
    for i in range(n):matrix[m+i][i:i+m+1]=[coeff(G,2,j) for j in range(m+1)]
    r=determinant(matrix)
    pair=reduce(r.subs({0:0})**2+E.subs({0:0})*r.derivative(0)**2)
    cols=[reduce(pair*S**i) for i in range(3)]
    norm=determinant([[coeff(col,1,i) for col in cols] for i in range(3)])
    return norm


def upper_norm():
    norm=weighted_norm(3,"bounded_b",7)
    p=8101
    assert {e[3] for e in norm.to_dict()}=={6} and norm.degrees()[4]==4
    lead=norm.to_dict()[(0,0,0,6,0)]
    assert int(lead.numerator)*pow(int(lead.denominator),-1,p)%p==437
    print("The raw second norm starts with T^6 P(b); deg P=4, P(0) mod 8101 = 437.")


if __name__=="__main__":
    upper_norm()
