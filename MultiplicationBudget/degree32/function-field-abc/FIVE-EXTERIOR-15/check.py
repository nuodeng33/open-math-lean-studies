"""Symbolic check of the motion and of the strict-chart exponents.

Use the pinned synthesis directory on PYTHONPATH. No random sampling.
"""
from fractions import Fraction as F

import sympy as sp


def planes():
    x, y, z, a, b, A, B, K, t, u, v, X = sp.symbols("x y z a b A B K t u v X")
    chi = z-a*(y-b)-b*(x-a)-A*(y-b)-B*(x-a)+2*A*B
    P = sp.Matrix([1, x-2*a, y-2*b, z-2*a*y-2*b*x+6*a*b])
    D = sp.Matrix([1,A,B,chi])

    def Q(V):
        h, m, n, w = V
        return h*(2*w+y*m+x*n-(2*z-x*y)*h)-3*m*n

    assert sp.expand(Q(D)-(A-P[1])*(B-P[2])) == 0
    assert sp.expand(Q(u*D+v*P)-u*(u+4*v)*Q(D)) == 0
    r = (8,6,5,3)
    E = (0,1,2,4)
    # In 2 S h = N^2 - h^2 + residue terms, h=M-S. Up through degree
    # 19 the right hand side is N^2. Check every coefficient involved.
    S = X**16+x*X**14+y*X**13+z*X**11+sum(sp.Symbol("s%d"%i)*X**i for i in [12,10,9])
    d,f = x-a,y-b
    N = X**12+d*X**10+f*X**9+sp.Symbol("n8")*X**8+(z-a*f-b*d)*X**7
    h = K*sum(w*X**k for k,w in zip(r,P))/2+sum(sp.Symbol("h%d"%k)*X**k for k in E)
    H = sp.Poly(2*S*h-K*N**2, X)
    assert all(H.nth(j)==0 for j in [24,23,22,21,19])
    L = sum(w*X**k for k,w in zip(r,D))
    delta = sp.Poly((S+h+t)**2-(S+h)**2-(S+t)**2+S**2+u*L,X)
    assert sp.Matrix([delta.nth(j) for j in r]) == (t*K*P+u*D).applyfunc(sp.expand)
    print("Affine five-slot shifts and both null directions verified.")


def chart_bounds():
    # (low weights, exponent of K, a and b exponents, principal index, min growth)
    for weights, k, a, b, j, m in [
        ((17,17,18,18),6,0,1,3,F(57,2)),
        ((11,11,12,12),3,0,1,3,F(57,2)),
        ((17,18,17,18),6,1,0,2,F(27)),
    ]:
        growth = [24,26,27,F(57,2)]
        s = [w-k-i for w,i in zip(weights,(0,a,b,a+b))]
        assert len(set(s)) == 1 and s[0] > 0
        gain = [F(w*m,weights[j])-growth[i] for i,w in enumerate(weights) if i!=j]
        gain.append(F(s[0]*m,weights[j])-16)
        assert min(gain)>0
        print(weights,"margins",*(str(t) for t in gain))
    assert F(24,7) > F(26,9) > max(F(27,10), F(29,12), 1)
    print("The 8:6 compact sector absorbs S0 and both remaining low terms.")


def direct():
    import a_shift_high as sh
    import a_linear_large as linear
    import a_linear_quartic as quartic
    import a_quadratic_large as quadratic
    # The constant slot only enters row 4 and does so linearly.
    assert sh.S[0] == sh.ctx.gens()[7]
    for i,f in enumerate(sh.ee+[sh.twin]):
        assert f.degrees()[7] == int(i==4)

    def order(rows, wt, drop):
        for i,row in enumerate(rows):
            assert row.degrees()[7]==int(i==4)
        return min(sum(wt.get(i,0)*n for i,n in enumerate(m))
                   for m in rows[4].monoms() if m[7])-drop

    def weights(side):
        return {0:2 if side else 5,1+side:5,37+side:5,40:5,
                **{j:23-j for j in range(7,22)},**{j:51-j for j in range(22,35)}}
    a = order(linear.rows, weights(False),5)
    b = order(quadratic.rows, weights(True),5)
    c = order(quartic.Ge+[quartic.F5],
              {0:5,1:5,34:5,35:9,37:5,**{j:23-j for j in range(7,22)},
               **{j:34-j for j in range(22,34)}},14)
    print("Direct orders for S0 in rho units",a,b,c)
    assert (a,b,c) == (36,24,27)
    assert a>=3*11 and b>=2*11 and c>=3*8


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use without -O")
    planes()
    chart_bounds()
    direct()
