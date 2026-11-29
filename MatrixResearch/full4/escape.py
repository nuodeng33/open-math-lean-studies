"""Rational certificates for two escaping branches on a compact ordered-node path.

Run with Python 3.10+; no external packages are needed. The existence proof
from these strict signs is given in the full4 research note.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations, combinations
from math import prod, isqrt


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self,other):
        other=box(other)
        return Interval(self.lo+other.lo,self.hi+other.hi)
    __radd__=__add__
    def __neg__(self):return Interval(-self.hi,-self.lo)
    def __sub__(self,other):return self+-box(other)
    def __rsub__(self,other):return box(other)+-self
    def __mul__(self,other):
        other=box(other)
        corners=[a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return Interval(min(corners),max(corners))
    __rmul__=__mul__
    def inv(self):
        if self.lo<=0<=self.hi:raise ArithmeticError("Unbounded reciprocal")
        return Interval(1/self.hi,1/self.lo)
    def __truediv__(self,other):return self*box(other).inv()
    def __rtruediv__(self,other):return box(other)*self.inv()
    def sqrt(self):
        if self.lo<0:raise ArithmeticError("Negative radicand")
        scale=2**96
        def down(x):return isqrt((x.numerator*scale**2)//x.denominator)
        return Interval(Q(down(self.lo),scale),Q(down(self.hi)+1,scale))


def box(a):
    return a if isinstance(a,Interval) else Interval(Q(a),Q(a))


@dataclass(frozen=True)
class Jet:
    val: Interval
    deriv: Interval

    def __add__(self,other):
        other=jet(other)
        return Jet(self.val+other.val,self.deriv+other.deriv)
    __radd__=__add__
    def __neg__(self):return Jet(-self.val,-self.deriv)
    def __sub__(self,other):return self+-jet(other)
    def __mul__(self,other):
        other=jet(other)
        return Jet(self.val*other.val,self.deriv*other.val+self.val*other.deriv)
    __rmul__=__mul__
    def __truediv__(self,other):
        other=jet(other)
        return Jet(self.val/other.val,(self.deriv*other.val-self.val*other.deriv)/(other.val*other.val))


def jet(a):
    return a if isinstance(a,Jet) else Jet(box(a),box(0))


def minors(t):
    # Direct row replacement in V, independent of the Cauchy-form implementation.
    c=[1+0*t,2+3*t,6+5*t,7+64*t]
    def det(S):
        total=jet(0)
        for p in permutations(range(4)):
            sg=(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
            row_terms=[prod([c[i]]*p[i],start=jet(1))*(p[i]+1 if i in S else 1)
                       for i in range(4)]
            total += sg*prod(row_terms,start=jet(1))
        return total
    volume=det(())
    return {S:det(S)/volume for k in range(1,4) for S in combinations(range(4),k)}


def contained(x,lo,hi,label):
    if not (Q(lo)<x.lo and x.hi<Q(hi)):
        raise AssertionError(f"{label} interval did not meet test: {float(x.lo)}, {float(x.hi)}")


def certify(lo,hi,I,direction,expected):
    a,b=Q(lo),Q(hi)
    i,j=I
    k,l=[u for u in range(4) if u not in I]
    D=minors(Jet(Interval(a,b),box(1)))
    def p(*S):return D[tuple(sorted(S))].val
    for t,sign in [(a,-direction),(b,direction)]:
        v=minors(Jet(box(t),box(1)))[I].val
        if not (v*sign).lo>0:raise AssertionError("Failed endpoint sign")
    deriv=D[I].deriv
    if not (deriv*direction).lo>0:raise AssertionError("Root is not simple")
    Y=-p(i)/p(j)
    U=(-p(i,j,l)/(24*Y*p(i,j,k))).sqrt()
    W=1/(24*Y*U)
    if min(Y.lo,U.lo,W.lo)<=0:raise AssertionError("Nonpositive limiting coordinate")
    # t(eps) = t(0) + eta*eps^2 + O(eps^3), from the rescaled second equation.
    base=(p(i,k)+p(j,k)*Y)*U+(p(i,l)+p(j,l)*Y)*W
    eta=(6-base)/(deriv*Y)
    for value,test,name in zip((Y,U,W,eta),expected,("Y","U","W","eta")):
        contained(value,*test,name)
    print(f"nodes path root in ({a}, {b}), diverging coordinates {i+1},{j+1}; "
          f"Y in {expected[0]}, U in {expected[1]}, V in {expected[2]}, eta in {expected[3]}.")


if __name__=="__main__":
    certify("0.00825324163777","0.00825324163778",(1,2),1,
            [(5,6),(1,2),("0.005","0.006"),("0.00058","0.0006")])
    certify("0.01905635866041","0.01905635866042",(0,2),-1,
            [("0.33","0.34"),("0.52","0.54"),("0.23","0.24"),("-0.64","-0.63")])
