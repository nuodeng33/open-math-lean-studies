"""Exact identities used by BOUNDED_ZERO.zh.md. Python 3.10+, python-flint 0.9.
Use one rational polynomial ring. Indices on the outer variable X start at zero.
No input tables or external elimination are used.
"""

from flint import fmpq_mpoly_ctx as PolynomialRing

names = ("A B k l chi c4 c2 c1 c0 a R6 R5 R4 R3 R2 R1 R0 "
         "p x y r b q Q t mu Db P0 D0 D1 D2 D4 f e g d0 beta U0 U1 U2 U4").split()
K = PolynomialRing.get(tuple(names))
(A, B, k, l, chi, c4, c2, c1, c0, a, r6, r5, r4, r3, r2, r1, r0,
 p, x, y, r, b, q, Q, t, mu, db, p0, v0, v1, v2, v4, f, e, g, d0,
 beta, u0, u1, u2, u4) = K.gens()
z = K.constant(0)
one = K.constant(1)


def check(test, where):
    if not test:
        raise ArithmeticError(where)


def plus(*v):
    s = [z] * max(map(len, v))
    for w in v:
        for i, h in enumerate(w):
            s[i] += h
    return s


def mul(v, w, *other):
    s = [z] * (len(v)+len(w)-1)
    for i, c in enumerate(v):
        if c:
            for j, d in enumerate(w):
                if d:
                    s[i+j] += c*d
    return mul(s, *other) if other else s


def sc(h, v):
    return [h*c for c in v]


def neg(v):
    return sc(-1, v)


def shift(v, i):
    return [z]*i+v


def div(v, w):
    check(w[-1] == 1, "nonmonic")
    m = len(w)-1
    a0 = v[:]
    h = [z] * max(0, len(a0)-m)
    for i in reversed(range(len(h))):
        h[i] = a0[m+i]
        for j, c in enumerate(w):
            a0[i+j] -= c*h[i]
    check(not any(a0[m:]), "remainder")
    return h, a0[:m]


def reduce_E(v):
    return tuple(c for i,c in enumerate(v) if i not in (0, 1, 2, 4) and c)


def proj(h):
    h = h+[z]*9
    return [h[6]-A*h[8], h[5]-B*h[8], h[3]-chi*h[8]]


def minor3(m):
    d, e0, f0 = m
    return sum(d[i]*(e0[(i+1)%3]*f0[(i+2)%3]-e0[(i+2)%3]*f0[(i+1)%3]) for i in range(3))


C = [c0, c1, c2, chi, c4, B, A, z, one]
L = [z, l, k, z, one]
R = [r0, r1, r2, r3, r4, r5, r6]
M = plus(mul(C, L), sc(a, C), R)
K0 = [z, B-l, A-k, z, one]
h = chi-A*l-B*k+2*k*l
u, v, w = 2*k-A, 2*l-B, 2*k*l-chi
j = r3+(l-B)*r6+(k-A)*r5


def triangular():
    D, H = C[:], M[:]
    D[0] = H[0] = z
    N = plus(sc(q,D), [z,u1,u2,z,u4])
    V = [z,v1,v2,z,v4]
    actual = plus(mul(C,H,H),neg(mul(C,N,N)),sc(d0,mul(D,H)),sc(e,mul(D,N)),
                  mul(plus(H,sc(t,N)),V),sc(f,H),sc(g,D))
    J = plus(H,[d0/2])
    T = plus(N,[-e/2])
    P = plus(V,[f-c0*d0])
    b0 = g-d0**2/4+e**2/4-c0*e*q-t*q*(f-c0*d0)
    normal = plus(mul(C,J,J),neg(mul(C,T,T)),mul(plus(J,sc(t,T)),P),sc(b0,C))
    check(not reduce_E(plus(normal,neg(actual))), "change of constants")
    check(M[7] == chi + A*l + B*k and M[9] == B+l and M[10] == A+k, "prefix")
    check(mul(C,M,M)[29] == 3*B+2*l, "odd high row")
    print("B1, constant shifts, prefix and degree 29 verified")


def projection():
    T = plus(sc(p,L), [z,y,x])
    P = plus(sc(p*p,L), [p0,2*p*y,2*p*x],sc(2*db,K0))
    S = plus(mul(mul(C,L),P),sc(a+mu,mul(C,P)),mul(R,P),neg(mul(C,T,T)),
             sc(-2*b,mul(C,T)),sc(-2*db,mul(C,C)))
    quot, rem = div(S,C)
    check([quot[i] for i in (8, 6, 5, 3)] == [0,0,0,-2*(x*y+db*h)], "B3")
    check(quot[4].derivative(names.index("P0")) == 1 and
          quot[4].derivative(names.index("b")) == -2*p, "constant chart")
    check([quot[i].derivative(names.index("b")) +
           2*p*quot[i].derivative(names.index("P0")) for i in (2,1)] ==
          [-2*x,-2*y], "low quotient")
    check(rem[7] == P[4]*(r3-B*r6-A*r5)+P[2]*r5+P[1]*r6, "B4")
    check(mul(P,T)[7] == 0, "zero seventh correction")
    check(proj(mul(L,K0)) == [0,0,-h] and proj(mul(L,L)) == [u,v,w], "kernel")
    check(w+(l-B)*u+(k-A)*v == 2*u*v-h, "constant pole")
    check(not any(plus(mul(C,M),neg(mul(C,C,L)))[17:]), "absorption high")
    check(plus(mul(C,M),neg(mul(C,C,L)))[15] == 0, "absorption 15")
    check(div(shift(R,2),C)[1][5] == r3-B*r6, "S axis, fifth row")
    P = plus(sc(p**2,L),[z,z,2*p])
    T = plus(sc(p,L),[z,z,one])
    check(proj(mul(T,P)) == [3*p**2+p**3*u,p**3*v,3*p**2*l+p**3*w], "S axis")
    check(div(mul(R,P),C)[1][7] == p**2*j+2*p*r5, "S axis, seventh row")
    check(-3*(one/2-2)-1 == 7*one/2, "S axis contradiction")
    print("B3, B4, unbounded constant and both zero-leading cases verified")


def branches(i):
    T = plus(L,[z]*i+[r])
    xi = 2*b-a+(r**2 if i == 2 else 0)
    P = plus(L,[z]*i+[2*r],[xi])
    j2, j1 = ((r**2, 2*r*(b-a)) if i == 1 else (2*r*(b-a)-k*r**2, -l*r**2))
    f0 = plus(mul(C,plus(T,[b]),plus(T,[b])),neg(mul(M,P)),sc(-t,mul(T,P)))
    check(not any(f0[11:]) and f0[10] == j2-r6 and f0[9] == j1-r5, ("upper",i))
    g0 = plus(mul(R,P),neg(mul(C,[z,r5,r6])),sc(t,mul(T,P)))
    check(g0[7] == j+2*r*R[7-i], ("seventh",i))
    check(proj(mul(P,T)) == plus([u,v,w],sc(3*r,proj(shift(L,i)))), ("large lambda",i))
    gvec = proj(g0)
    mat = [[el.derivative(names.index(key)) for key in ("R4","R2","R1")] for el in gvec]
    k1, l1 = P[2],P[1]
    check(mat == [[k1-A,1,0],[l1-B,0,1],[-chi,l1,k1]], ("rank",i))
    check(minor3(mat) == -chi + A*l1+B*k1-2*k1*l1, ("det",i))
    test = gvec[2]-l1*gvec[0]-k1*gvec[1]
    check([test.derivative(names.index(s)) for s in ("c1","c2")] == [-r6,-r5],
          ("rank-loss compatibility",i))
    print("B5, B6, B7 and exceptional rank row verified on axis", i)


if __name__ == "__main__":
    triangular()
    projection()
    branches(1)
    branches(2)
