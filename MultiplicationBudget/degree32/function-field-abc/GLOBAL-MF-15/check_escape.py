"""Rational checks for ESCAPE.md; pinned degree32/synthesis on PYTHONPATH."""
from functools import reduce
from itertools import combinations

from a_uniform_axis import E,sub,v,eps,U,W,L,G,p,q,J,delta,o,zz


def gcd(polys):
    return reduce(lambda a,b: a.gcd(b),polys,zz)


def det(mat):
    if len(mat)==1:
        return mat[0][0]
    return sum(((-1)**i*b*det([r[:i]+r[i+1:] for r in mat[1:]])
               for i,b in enumerate(mat[0]) if b),zz)


def pole(side,d):
    # Linear head side=0; quadratic head side=1.
    # At d=0,1 retain the constant / mixed term with S13 as appropriate.
    rows=[sub(sub(P,{5+side:o,35:d*o,**{j:zz for j in range(22,35)}}),
                {6-side:(v[21-side]-v[37+side])/4,18:J+3*v[20]*v[21]/4}) for P in E]
    small=[0,1,37,40] if not side else [2,38,40,(0,20)]
    main=2-side
    m=-3*L*L-d*o*3/4
    R=L*(4*L**2+3*d)
    vals=[]
    for ri,P in enumerate(rows):
        if ri==2-side:continue
        row=[]
        # No terms of smaller order, even allowing d to vary.
        for i in small:
            F=P.derivative(i) if isinstance(i,int) else P.derivative(i[0]).derivative(i[1])
            A=sub(F,{j:zz for j in range(41) if j not in [3,4,main]})
            A=sub(A,{4:d*o/8-L**2/2})
            assert A.degrees()[main]<=4
            row.append(sum((c*m**(4-a[main])*R**a[main]*L**a[3]
                            for a,c in A.to_dict().items()),zz))
        vals.append(row)
    g=gcd(det([vals[j] for j in ii]) for ii in combinations(range(7),4))

    assert g==(L*(4*L**2+3)*(4*L**2+1)**10/4194304 if d else L**43)
    print("pole",side,d,g.factor())


def supports():
    for side in [0,1]:
        rows=[sub(sub(P,{5+side:o,**{j:zz for j in range(22,35)}}),
                  {6-side:(v[21-side]-v[37+side])/4,18:J+3*v[20]*v[21]/4}) for P in E]
        for ri,P in enumerate(rows):
            if ri==2-side:continue
            for mm in P.monoms():
                if not side:
                    # S14 and all remaining S_i can also be present.
                    assert sum(mm[j] for j in (0,1,37,40))
                elif not any(mm[j] for j in (2,38,40)):
                    assert mm[0] and sum(mm[j]*(23-j) for j in range(7,22))>=3
    print("pole supports checked")


def linear():
    LL=U*W/2
    GG=-LL**2/2+delta/8
    polys=[sub(P,{0:o,5:o,6:zz,3:LL,4:GG,
                  **{j:zz for j in range(7,35)}}) for P in E]
    assert not polys[0]
    indices=[(1,i) for i in range(2,6)]+[(2,3),(2,4)]
    zs=[polys[i].resultant(polys[j],35) for i,j in indices]
    a,b=[gcd(Z.resultant(zs[0],i) for Z in zs[1:]) for i in (1,2)]
    assert a==W**8 and b==(U+1)**2*(3*U+1)/3
    assert polys[1].subs({2:0})==-3*(U+2)*delta/4
    assert polys[6].subs({2:0,35:0})==2*U**3-4*U**2-14*U-8
    print("linear",a.factor(),b.factor())
    # E5+2E4 has no first dependence on R8 at the endpoint.
    assert all(not P.derivative(27) for P in E[:4])
    shifts={0:o,1:-o,5:o,**{j:zz for j in range(2,41) if j!=5}}
    assert not sub((E[5]+2*E[4]).derivative(27),shifts)
    print("linear endpoint R8 slope checked")


def quadratic():
    GG=U+o-2*(1-L)-(1-L)**2/2+delta/8
    polys=[sub(P,{0:o,6:o,4:GG,**{j:zz for j in range(7,35) if j!=20}}) for P in E]
    cut={2:0,5:0,20:0}
    A=polys[1].subs(cut)
    mat=[[P.derivative(i).subs(cut) for i in (2,5,20)] for P in polys]
    M=[det([mat[i] for i in I]) for I in combinations((0,2,3,4,5,6,7),3)]
    M=[P for P in M if P]
    assert len(M)==20
    zs=[A.resultant(P,35) for P in M[:5]]+[M[0].resultant(P,35) for P in M[1:6]]
    g,h=[gcd(Z.resultant(zs[0],i) for Z in zs[1:]) for i in (1,3)]
    assert g==(L-1)**17 and h==(U+1)**17
    assert A.subs({1:-1,3:1})==delta/4
    print("quadratic",g.factor(),h.factor())


def octic():
    x,y,z,a,b=v[11:16]
    D,F=x-a,y-b
    g=z-a*F-b*D
    A,B,C=x-2*a,y-2*b,z-2*a*y-2*b*x+6*a*b
    t,n=2*A-D,2*B-F
    H=z-3*a*y-3*b*x+12*a*b
    assert 2*(C+A*B)-D*n-F*t-g==H
    assert g-2*t*F-2*n*D+6*t*n==H+2*(x-4*a)*(y-4*b)
    print("octic contradiction verified")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    octic()
    supports()
    for i in (0,1):
        for d in (0,1):
            pole(i,d)
    linear()
    quadratic()
