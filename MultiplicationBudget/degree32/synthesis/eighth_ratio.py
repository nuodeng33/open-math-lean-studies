"""A moving ratio in the singular locus and its two projective bundles."""
from fractions import Fraction
from itertools import combinations
from math import prod

from sympy import Matrix, Poly, expand, lambdify, symbols

from eighth_block import mix
from eighth_cubic import M3, W, bc, bd, c, d5, d6, f, k, m, n, p, r, t, v0, z

f1,n1,m1,f2,n2,m2,h,w,d,chi=symbols("f1 n1 m1 f2 n2 m2 h w d chi")
var=[c,k,r,t,f1,n1,m1,f2,n2,m2,h,w,d]


def system():
    a1={f:f1,n:n1,m:m1,d6:0,d5:0,p:1};a2={f:f2,n:n2,m:m2,d6:d,d5:1,p:1}
    V1,V2=[tuple(v.subs(q) for v in v0) for q in [a1,a2]]
    mixed=expand((mix(V1,V2)+h*(bc+z*bd)+w*bd-chi*d*z**6-z**5).subs(p,1))
    rows=Matrix([g.subs(q) for q in (a1,a2) for g in W]+[mixed.coeff(z,i) for i in range(7)])
    low=[mix(V1,V1),expand(bc+z*bd),bd]
    return rows,Matrix([[g.coeff(z,i) for g in low] for i in range(5)])


points=[
    [0,9,9,2,7,1,10,10,6,4,3,1,2],
    [4,2,1,10,0,1,4,4,3,0,1,9,9],
    [7,7,0,6,6,2,8,2,7,3,2,4,3],
    [8,4,5,4,9,10,4,1,10,6,0,3,7],
]


def verify_points():
    rows,low=system()
    G=lambdify((*var,chi),list(rows),'math',cse=True)
    q=11
    def ev(xs):
        vals=G(*xs,4)
        assert all(isinstance(x,int) for x in vals)
        return Matrix([x%(q*q) for x in vals])
    dets=[]
    for pt in points:
        b0=ev(pt)
        assert all(x%q==0 for x in b0)
        J=Matrix.hstack(*[(ev([v+q*(i==j) for i,v in enumerate(pt)])-b0)/q for j in range(13)])
        dets.append(J.det()%q)
        cut={**dict(zip(var,pt)),p:1}
        K=M3.subs(cut)
        assert K[:2,:2].det()%q and not K[:,:3].det()%q
        assert all(K[:,[0,1,j]].det()%q for j in (3,4))
        assert pt[6] and pt[-1]
        T=low.subs(cut)
        assert any(T.extract(ix,range(3)).det()%q for ix in combinations(range(5),3))
    assert dets==[5,10,9,5]
    print("Four distinct simple ratio points at chi=4 mod 11, Jacobians",dets)


def verify_weights():
    # We never set a weight-one source coordinate to 1 for this check.
    base={c:(1,0,0),p:(1,0,0),r:(2,0,0),k:(2,0,0),t:(3,0,0)}
    def check(Y,weights,target):
        for mon in Poly(Y,*weights).monoms():
            if not any(mon) and Y==0:
                continue
            assert tuple(sum(i*a for i,a in zip(mon,v)) for v in zip(*weights.values()))==target
    src={m:1,n:2,f:3,d6:2,d5:3}
    for a,b in [(1,0),(0,1)]:
        wt={**base,**{v:(j,a,b) for v,j in src.items()}}
        for i,j in zip(W,[7,6,4]):
            check(i,wt,(j,a,b))
        for i,j in zip(v0,[1,2,1,2,3,3,5,8]):
            check(i,wt,(j,a,b))
    first=symbols("i0:8")
    second=symbols("j0:8")
    wt={**base,h:(2,1,1),w:(3,1,1),d6:(2,0,1),d5:(3,0,1)}
    for i,j,l in zip(first,second,[1,2,1,2,3,3,5,8]):
        wt[i]=(l,1,0)
        wt[j]=(l,0,1)
    P=expand(mix(first,second)+h*(bc+z*bd)+w*bd)
    for i in range(7):
        check(P.coeff(z,i),wt,(8-i,1,1))
    check(P.coeff(z,6)*d5-P.coeff(z,5)*d6,wt,(5,1,2))
    print("All line bundle degrees verified on unnormalized formulas.")


def verify_strata():
    # Weight of the first nonzero slot in each direction.
    for A in (1,2,3):
        for B,drop in [(1,0),(2,1),(3,3)]:
            for both_zero in (False,True):
                lost=both_zero*max(0,A+B-4) + int((A,B)!=(1,1))
                codim=A-1+drop+2*both_zero
                assert codim>=lost
                # When d6=d5=0 and the two vectors are independent.
                assert A-1+B-1+2+2*both_zero > both_zero*max(0,A+B-4)+1
    assert 5>3+1  # only h,w present


def pushforward(A):
    # [z^3] for the rank seven bundle at the root a=A*H.
    coeff=[2,A+5,0,0]
    for i in [4,6,7]+[A+j for j in range(4,9)]:
        for j in (3,2,1):
            coeff[j]+=i*coeff[j-1]
    for i in [1,2,3,2,3,2+A,3+A]:
        for j in (1,2,3):
            coeff[j]-=i*coeff[j-1]
    return coeff[3]


def upper_bound():
    assert [pushforward(A) for A in (-1,-2,-3)]==[3644,2487,1608]
    # Rank three bundle, then divide by the finite flat cover of the chart.
    vals=[Fraction(pushforward(A)*prod(A+i for i in (4,6,7)),
                   12*prod(A+i for i in (1,2,3) if A+i))
          for A in (-1,-2,-3)]
    assert vals==[13665,-8290,804] and sum(vals)==6179
    print("Generic perturbed intersection on the cover:",12*sum(vals))
    print("Before removing the forced diagonal:",sum(vals))



def self_pair(A):
    coeff=[1,0,0,0]
    for i in range(4,9):
        for j in (3,2,1):
            coeff[j]+=(2*A+i)*coeff[j-1]
    for i in (2,3):
        for j in (1,2,3):
            coeff[j]-=(2*A+i)*coeff[j-1]
    return coeff[3]


def coherent_bound():
    assert [self_pair(A) for A in (-1,-2,-3)]==[444,240,140]
    contributions=[Fraction(self_pair(A)*prod(A+i for i in (4,6,7)),
                            12*prod(A+i for i in (1,2,3) if A+i))
                   for A in (-1,-2,-3)]
    assert contributions==[1665,-800,70] and sum(contributions)==935
    for i in (1,2,3):
        assert i-1+2 > max(0,2*i-4)
    print("Forced diagonal intersection on the cover:",12*sum(contributions))
    print("Moving upper bound:",6179-sum(contributions))


if __name__=="__main__":
    verify_points()
    verify_weights()
    verify_strata()
    upper_bound()
    coherent_bound()
