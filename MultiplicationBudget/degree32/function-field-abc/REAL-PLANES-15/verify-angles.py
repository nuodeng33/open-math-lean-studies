"""Check the exceptional angular charts in section 6 over QQ.

The e=1,2 table and the two slopes in section 5 are also checked
directly in the pre-existing ../J44BP/verify-plane.py.
"""
import sympy as S


def same(left, right=0):
    difference = S.cancel(left - right)
    if difference != 0:
        raise AssertionError(S.factor(difference))


def at_zero(r, t, other=None):
    num, den = S.fraction(S.cancel(r))
    replacements = {t: 0}
    if other is not None:
        replacements[other] = 0
    if den.subs(replacements) == 0:
        raise AssertionError("undefined at the origin")
    return S.cancel(num.subs(t, 0) / den.subs(t, 0))


def infinity():
    k, s, j, D, x, y, z = S.symbols("k s j delta x y z")
    m12, m10, m9, m7, n6, n5, n3 = S.symbols("m12 m10 m9 m7 n6 n5 n3")
    h, a, b = 2*j*D, 1/(k*s), D/k
    d, f = x-a, y-b
    g = z-a*f-b*d
    q = h/g
    m = m12-a*d
    H6, H5 = m10-b*f-d*m, m9-a*g-f*m
    H3 = m7-g*m-a*H5-b*H6
    u = n6-q*H6-j*(x-2*a)
    w = n5-q*H5-j*(y-2*b)
    r = n3-q*H3-j*(z-2*a*y-2*b*x+6*a*b)
    leading = [at_zero(t, k, s) for t in
               (s*u/a, s*w/b, s*r/(a*b), q*f/k, q*d/k, q/k)]
    expected = [j*(2*s-1), j*(2*s+1), j*(2-6*s), -j*D*s, -j, 0]
    for lhs, rhs in zip(leading, expected):
        same(lhs, rhs)
    U, V, T = leading[:3]
    R = T+3*(U+V)
    A, B = -2+R/(2*V), -2+R/(2*U)
    W = 2+A+B+2*A*B
    same(A.subs(s, 0), -1)
    same(B.subs(s, 0), -3)
    same(W.subs(s, 0), 4)
    return A, B, W


def cubic():
    p, s, d, C, D = S.symbols("p s d C delta")
    F = 2*p**2-3
    X = p*(F+C*(p+1)*(p-2))
    Z = (1+d*p)*F+C*(3*p-1)*(p+2)
    U, V, T = 2-p, 2+p, 2*p-6  # j=1
    R = T+3*(U+V)
    A, B = -2+R/(2*V), -2+R/(2*U)
    W = 2+A+B+2*A*B
    same(U*V*W, -2*F)
    # Normalization P12=j=1, P22=d*delta.
    z, beta = 2*D*C, D/p
    m = -z/(2*beta)
    same(-p*F + m*A*U*V, -X)
    same(-(1+d*p)*F + m*beta*B*U*V/D, -Z)
    A, B, W = infinity()
    m = z/(D*W)
    same(-1 + m*A, -s**3*X.subs(p, 1/s)/(2-3*s*s))
    same(-s-d + m*s*B, -s**3*Z.subs(p, 1/s)/(2-3*s*s))
    g = S.cancel(X/p)
    H = 9*C**2+28*C+24
    same(S.discriminant(g, p), H)
    same(S.discriminant(H, C), -80)
    same(g.subs(C, -2), 2*p+1)
    same(Z.subs(p, 0), -3-2*C)
    same((p+1)*(p-2)*Z-(3*p-1)*(p+2)*g,
         F*p*(d*(p+1)*(p-2)-2*(p+3)))
    print("infinite p, cubic pair, vertical direction, common-root bound verified")


def moments():
    j, h, n6, n5, m0, m1, m2, m3, m4 = S.symbols("j h n6 n5 m0:5")
    M = S.Matrix([[m0,m1,m2],[m1,m2,m3],[m2,m3,m4]])
    c, a, b, r6, r5 = S.symbols("c a b r6 r5")
    L = S.Matrix([[j,0],[h,j]])
    p = L.T*S.Matrix([a,b])
    R = M*S.Matrix([c,p[0],p[1]])
    ordinary = 2*L*(R[1:, :].subs(c, -R[0].subs(c, 0)/m0))
    schur = M[1:,1:]-M[1:,:1]*M[:1,1:]/m0
    for lhs, rhs in zip(ordinary, 2*L*schur*p):
        same(lhs, rhs)
    r0, r1, r2 = R.subs(m0, 0)
    l = -j**2*r0/h
    K6 = j*r1+h*r0+n6*l/j
    K5 = j*r2+h*r1+n6*r0+n5*l/j
    y = 2*K5.subs(c, -(r6/2+K6.subs(c, 0))/(j*m1)) + r5
    same(y.diff(r6), -(h/j+m2/m1))
    same(y.diff(r5), 1)
    same(2*l.subs({a:-h/2,b:0}), j**3*m1)
    print("ordinary and swapped high-coordinate derivatives verified")


if __name__ == "__main__":
    cubic()
    moments()
