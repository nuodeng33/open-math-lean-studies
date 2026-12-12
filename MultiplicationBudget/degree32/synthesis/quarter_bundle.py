"""Finite boundary of the projectivized double-direction system."""
from sympy import Matrix, cancel, expand, gcd, resultant, symbols
from quarter_rank import c, k, p, r, t, a, u, v, b, d, g, m, n, f, j, Ue, Ve
from quarter_rank import x, y, i, l, o, s, dv, solvehead

F1,F2=symbols('F1 F2')
A=Matrix(solvehead({})[0][:3]).jacobian([f,n,m])


def second_slot(direction):
    _,aux=solvehead(direction)
    return {i:direction[m],l:direction[n],o:direction[f],x:-2*direction[m],
            y:aux[j],s:aux[Ue],dv:aux[Ve]}


def pairing(first,second):
    sub=second_slot(second)
    return Matrix([expand(q.xreplace(sub)) for q in solvehead(first)[0][3:]])


def solve(rows,pivots):
    sub={}
    for row,variable in pivots:
        B=expand(rows[row].xreplace(sub))
        e=B.diff(variable)
        assert e.is_number and e
        sub[variable]=expand(variable-B/e)
    extra=[expand(row.xreplace(sub)) for idx,row in enumerate(rows) if idx not in dict(pivots)]
    return extra,sub


def self_pair():
    N={m:0,n:1,f:f}
    E={m:0,n:0,f:1}
    assert pairing(N,N)[0]==-6
    assert expand(pairing(E,E)[2].subs(a,0))==-2
    M={m:1,n:n,f:f}
    _,sub=solve(list(A*Matrix([f,n,1])),[(0,v),(1,d),(2,g)])
    Y=[expand(g0.xreplace(sub)) for g0 in pairing(M,M)]
    rows,_=solve(Y,[(0,u),(2,b)])
    cut={n:a+2*c+3*p,f:3*c**2+a*p,k:p**2+3*a**2,r:c**2+7*a**2,t:p**3+5*c**3+3*a**3}
    I,J,L=[expand(q.xreplace(cut)) for q in rows]
    assert 2*I.coeff(a,3)==75
    assert gcd(resultant(I,J,a),resultant(I,L,a))==1
    print("Proportional directions: two contradictions and a three-variable homogeneous slice.")


def plane(first,second,pivots):
    T=Matrix.hstack(pairing(first,first),pairing(first,second),pairing(second,second))
    rows=list(A*Matrix([first[f],first[n],first[m]]))+list(A*Matrix([second[f],second[n],second[m]]))
    extra,sub=solve(rows,pivots)
    return T.applyfunc(lambda q0:expand(q0.xreplace(sub))),extra[0]


def independent():
    R,E=plane({m:0,n:1,f:F1},{m:1,n:0,f:F2},[(0,u),(3,v),(1,b),(2,d),(5,g)])
    t0=cancel(t+E/(2*(F1**2+F2)))
    assert t0.is_polynomial() and not t0.has(t)
    assert expand(E+2*(F1**2+F2)*(t-t0))==0
    for sub in [{F2:-F1**2},{t:t0}]:
        cut={k:a**2+2*c**2,p:a-3*c,r:c**2+a*c,F1:a+2*c,t:c**3-a**3,F2:a**2-c**2}
        cut.update({key:val.xreplace(cut) for key,val in sub.items()})
        X=R.applyfunc(lambda q:expand(q.xreplace(cut)))
        U,V=[X.extract([0,1,j0],range(3)).det() for j0 in [2,3]]
        assert gcd(U,V).is_number
    E0={m:0,n:0,f:1}
    X,E=plane(E0,{m:1,n:F1,f:0},[(0,a),(1,v),(2,b),(4,d),(5,g)])
    assert E.diff(t)==-2
    pt={c:1,p:2,k:5,r:7,t:11,F1:3,u:4}
    assert X.subs(t,t+E/2).subs(pt).extract([0,2,3],range(3)).det()==864
    X,E=plane(E0,{m:0,n:1,f:0},[(0,a),(3,u),(1,v),(2,b),(5,d)])
    assert E==0 and X.subs(pt).extract([0,2,3],range(3)).det()==72
    print("Independent directions: coprime minor pairs, then nonzero minors 864,72.")


def degree():
    # Class of each group of directions is a or b. Set the base class to 1.
    from math import prod
    from sympy import Poly
    X=symbols('X')
    coeff=[1,0,0,0,0,0]
    for q in [4,6,7]+[X+j0 for j0 in range(2,9)]:
        for h0 in range(5,0,-1):
            coeff[h0]+=q*coeff[h0-1]
    for q in [1,2,3,1,X+2,X+3]:
        for h0 in range(1,6):
            coeff[h0]-=q*coeff[h0-1]
    assert expand(coeff[5])==X**5+80*X**4+1625*X**3+13300*X**2+47544*X+61650
    P=Poly(coeff[5]*prod(X+j0 for j0 in (4,6,7)),X)
    rem0=P.rem(Poly((X+1)**2*(X+2)*(X+3),X))
    assert rem0.all_coeffs()==[533880,4053060,10429020,9237240]
    assert rem0.LC()==12*44490
    for i0,e in [(1,0),(2,2),(3,3)]:
        for j0,f0 in [(1,0),(2,2),(3,3)]:
            assert i0+j0-2 < 2+e+f0
    print("Thirteen projective equations: 533880 on the cover, 44490 after division.")


def support_check():
    # Weighted perturbations on the coordinate strata.
    from itertools import combinations
    def subsets(rng):
        for m0 in range(1,len(rng)+1):
            yield from combinations(rng,m0)
    weights=(1,1,2,3,2,3)
    for base in [(1,1,1,2,2,3),(2,2,3),(2,2),(3,)]:
        available={0}
        for _ in range(8):
            available |= {u0+v0 for u0 in available for v0 in base if u0+v0<=8}
        survivors=[]
        for first in subsets(range(4)):
            U=[weights[j0] for j0 in first]
            for second in subsets(range(6)):
                V=[weights[j0] for j0 in second if j0<4]
                free=[weights[j0] for j0 in second if j0>=4]
                co=6-len(base)+4-len(first)+6-len(second)
                lost=sum(not any(j0-v0 in available for v0 in group)
                         for group in (U,V) for j0 in (4,6,7))
                terms=free+[u0+v0 for u0 in U for v0 in V]
                lost+=sum(not any(j0-v0 in available for v0 in terms) for j0 in range(2,9))
                assert co>=lost
                if co==lost:
                    survivors.append((first,second))
        expected={
            (1,1,1,2,2,3):[((0,1,2,3),(0,1,2,3,4,5))],
            (2,2):[((0,1,3),(0,1,3,4))],
        }
        assert survivors==expected.get(base,[])
    print("Only full support and one even-weight support survive a general weighted perturbation.")


def even_support():
    from sympy import Poly
    X=symbols("X")
    coeff=[1,0,0]
    for q in [7]+[X+j0 for j0 in (2,4,6,8)]:
        for h0 in [2,1]:
            coeff[h0]+=q*coeff[h0-1]
    for q in [1,1,3,X+2]:
        for h0 in [1,2]:
            coeff[h0]-=q*coeff[h0-1]
    assert expand(coeff[2])==3*X**2+42*X+123
    rem0=Poly((X+7)*coeff[2],X).rem(Poly((X+1)**2*(X+3),X))
    assert rem0.all_coeffs()==[48,396,852]
    assert 533880==12*44478+3*48 and 44478%2==0
    print("Weighted full-support length 44478, even. The exceptional length on the cover is 3*48.")


if __name__=="__main__":
    self_pair()
    independent()
    degree()
    support_check()
    even_support()
