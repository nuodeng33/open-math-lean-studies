"""Exact eliminant + algebraic branch recovery for candidate four-node counterexamples.

The only numerical component is certified Arb interval evaluation for the
signs at isolated real roots. A failed isolation or nonsimple fiber gives an
exception and is never classified as a counterexample. Requires python-flint.
"""

from fractions import Fraction as Q
from math import prod
import sys

from search import bivariate, chart, normalized_minors, det
from flint import arb, arb_poly, ctx as precision, fmpq, fmpq_mpoly_ctx, fmpq_poly


def univar(coeff):
    if not coeff:
        return fmpq_poly([])
    return fmpq_poly([coeff.get(i,0) for i in range(max(coeff)+1)])


def in_z(expr, mod):
    columns = [{} for _ in range(expr.degrees()[1]+1)]
    for (i,j),v in expr.to_dict().items():
        columns[j][i]=v
    return trim([univar(c) % mod for c in columns])


def trim(arr):
    while arr and not arr[-1]:
        arr.pop()
    return arr


def reciprocal(a, modulus):
    d,s,_=a.xgcd(modulus)
    if d.degree()!=0:
        raise ArithmeticError("Not invertible in the eliminant factor field")
    return (s/d[0]) % modulus


def zz_rem(a,b,p):
    work=a[:]
    inv=reciprocal(b[-1],p)
    while len(work)>=len(b):
        shift=len(work)-len(b)
        scale=(work[-1]*inv) % p
        for j in range(len(b)):
            work[j+shift] = (work[j+shift]-scale*b[j]) % p
        trim(work)
    return work


def eval_reduced(poly,z,p):
    val=fmpq_poly([])
    for c in reversed(in_z(poly,p)):
        val=(c+z*val) % p
    return val


def strip(poly, y,z):
    keys=list(poly.to_dict())
    return poly // (y**min(i for i,j in keys)*z**min(j for i,j in keys))


def count(nodes):
    p=normalized_minors(nodes)
    if p[tuple(range(4))] != 24: raise ValueError("wrong normalization")
    mat=fmpq_mpoly_ctx.get(("y","z"))
    y,z=mat.gens()
    def cv(a): return fmpq(a.numerator,a.denominator)
    f,g,l,r=bivariate(p,y,z,cv)
    f,g=strip(f,y,z),strip(g,y,z)
    result=strip(f.resultant(g,"z"),y,z)
    if result.is_zero(): raise ValueError("Identically zero eliminant")
    positive=0
    degrees=[]
    unknown=[]
    ranks=[]
    for fact,_ in result.factor()[1]:
        poly=univar({i:s for (i,j),s in fact.to_dict().items()})
        degrees.append(poly.degree())
        v,h=in_z(f,poly), in_z(g,poly)
        while h: v,h=h,zz_rem(v,h,poly)
        if len(v)==1: continue  # Common root at infinity only.
        if len(v)!=2:
            unknown.append(poly.degree())
            continue
        zz=(-v[0]*reciprocal(v[1],poly)) % poly
        if eval_reduced(f,zz,poly) or eval_reduced(g,zz,poly):
            raise ValueError("Physical polynomial reduction failed")
        L,R=eval_reduced(l,zz,poly), eval_reduced(r,zz,poly)
        if not zz or not L or not R: continue
        # Compare endpoint coordinates including x,w. In l and r they
        # carry the common positive denominator (delta*24*y^2*z^2)^2.
        perm,delta,_=chart(p)
        delta=cv(delta)
        ys=fmpq_poly([0,1])%poly
        den=(delta*24*ys**2*zz**2)**2 % poly
        norm=reciprocal(den,poly)
        xx=L*norm % poly
        ww=R*norm % poly
        diag=[None]*4
        for s,vv in zip(perm,[xx,ys,zz,ww]): diag[s]=vv
        assert all(diag)
        delta_adj=[(a-b)%poly for a,b in zip(diag,diag[1:])]
        at_precision=None
        for bits in (128,256,512,1024,2048):
            with precision.workprec(bits):
                roots=poly.complex_roots()
                if sum(mult for _,mult in roots)!=poly.degree():
                    raise ValueError("Incomplete root isolation")
                pos=0
                order=[]
                retry=False
                for root,mult in roots:
                    if not root.imag.is_zero():
                        if root.imag.contains(0): retry=True;break
                        continue
                    xx0=root.real
                    values=[arb_poly(s.coeffs())(xx0) for s in diag]
                    if any(t<0 for t in values):continue
                    if not all(t>0 for t in values):retry=True;break
                    pos+=1
                    ds=[0 if not d else arb_poly(d.coeffs())(xx0) for d in delta_adj]
                    if any(d!=0 and not(d>0 or d<0) for d in ds):retry=True;break
                    # Orientation of the full four-equation coefficient map.
                    # A nonzero interval sign certifies a simple real solution.
                    jac=[[sum(arb(cv(v))*prod(values[j] for j in S if j!=i)
                              for S,v in p.items() if len(S)==k and i in S)
                          for i in range(4)] for k in range(1,5)]
                    jacdet=det(jac)
                    if not (jacdet>0 or jacdet<0):retry=True;break
                    ori=1 if jacdet>0 else -1
                    # Signs of the zero-eigenvalue right kernel in the
                    # monomial basis for f-Df'. A nonzero cofactor row is a
                    # spanning kernel vector. Only decide strict patterns.
                    nvals=[arb(cv(cc)) for cc in nodes]
                    M=[[cc**j*(1-(j+1)*zi) for j in range(4)]
                       for cc,zi in zip(nvals,values)]
                    coef=None
                    for rmiss in range(4):
                        cof=[(-1)**(rmiss+jmiss)*det([[M[i][j] for j in range(4) if j!=jmiss]
                              for i in range(4) if i!=rmiss]) for jmiss in range(4)]
                        if all(t>0 or t<0 for t in cof):
                            coef=tuple(1 if t*cof[0]>0 else -1 for t in cof)
                            break
                    order.append((tuple(1 if d>0 else -1 if d<0 else 0 for d in ds),coef,ori))
                if not retry:
                    at_precision=bits
                    positive+=pos
                    ranks.extend(order)
                    break
        if at_precision is None:raise ArithmeticError("Sign isolation inconclusive")
    return positive, degrees, unknown,ranks


if __name__=="__main__":
    data=list(map(Q,sys.argv[1:]))
    N,degs,unknown,patterns=count(data)
    print("nodes",*data,"positive solutions",N,"eliminant factor degrees",degs,
          "nonlinear residual gcd factors",unknown,"ordering patterns",patterns)
