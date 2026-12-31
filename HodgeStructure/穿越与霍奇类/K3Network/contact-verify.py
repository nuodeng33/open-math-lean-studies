"""Exact check of the explicit contact septic over Q and its reduction at 1009.
Uses the Python standard library only. Run with python contact-verify.py.
"""
from fractions import Fraction as Rat
from math import comb, isqrt, prod

if not __debug__:
    raise RuntimeError("do not disable checks with -O")
prime = 1009
assert all(prime % d for d in range(2, isqrt(prime)+1))
r, q = (0, 2, 7, 11, 19, 23), (3, 6, 13, 35)
all_t = r+q
assert len({u % prime for u in all_t}) == 10
bits = 5551


def rat_solve(rows, n):
    """Exact rational elimination with one right-hand side."""
    a = [list(map(Rat, row)) for row in rows]
    assert all(len(row) == n+1 for row in a)
    rank = 0
    piv = []
    for j in range(n):
        nz = next((k for k in range(rank, len(a)) if a[k][j]), None)
        if nz is None:
            continue
        a[rank], a[nz] = a[nz], a[rank]
        p = a[rank][j]
        a[rank] = [x/p for x in a[rank]]
        for k, row in enumerate(a):
            if k != rank and row[j]:
                a[k] = [x-row[j]*y for x, y in zip(row, a[rank])]
        piv.append(j)
        rank += 1
    assert all(not any(row) for row in a[rank:])
    # All free variables are assigned 1.
    v = [Rat(1)]*n
    for i, j in enumerate(piv):
        v[j] = a[i][-1] - sum(a[i][k] for k in range(n) if k not in piv)
    assert all(sum(x*y for x, y in zip(row, v)) == row[-1] for row in rows)
    return rank, v


def mod(x):
    x = Rat(x)
    return x.numerator * pow(x.denominator, -1, prime) % prime


def rank_mod(rows):
    """Independent forward elimination over the prime field."""
    basis = {}
    for row in rows:
        row = list(map(mod, row))
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                inv = pow(row[j], -1, prime)
                basis[j] = [x*inv % prime for x in row]
                break
            row = [(x-row[j]*y) % prime for x, y in zip(row, basis[j])]
    return len(basis)


def sign(i, j):
    return -1 if i and j and bits & (1 << (3*(i-1)+j-1)) else 1


eq = []
for i, a in enumerate(r):
    for j, b in enumerate(q):
        row = [0]*25
        row[2*i:2*i+2] = [1, b]
        row[12+3*j:15+3*j] = [-sign(i, j)*a**k for k in range(3)]
        eq.append(row)
rho, v = rat_solve(eq, 24)
assert rho == rank_mod(eq) == 23
L = {a: v[2*i:2*i+2] for i, a in enumerate(r)}
H = {b: v[12+3*j:15+3*j] for j, b in enumerate(q)}
for f in list(L.values())+list(H.values()):
    assert mod(f[-1])
    assert all(mod(sum(c*x**j for j, c in enumerate(f))) for x in all_t)
    if len(f) == 3:
        assert mod(f[1]**2 - 4*f[0]*f[2])
print("signs", ["".join("+" if sign(i, j) == 1 else "-" for j in range(4))
                for i in range(6)])
print("kernel rank of equations", rho, "nullity", 24-rho)
print("kernel Q", ", ".join(map(str, v)))
print("kernel mod 1009", list(map(mod, v)))


def mul(f, g):
    h = [0]*(len(f)+len(g)-1)
    for a, c in enumerate(f):
        for b, d in enumerate(g):
            h[a+b] += c*d
    return h


def powers(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]


def pull(i, j, t, k):
    # coefficient of z^k in (t*z)^i (-t-z)^j, Z=1
    if not (i <= k <= i+j):
        return 0
    return t**i * (-1)**j * comb(j, k-i) * t**(j+i-k)


polys = []
s7 = powers(7)
for t in all_t:
    if t in r:
        group, f, coefficient = r, L[t], prod(t-x for x in q)
    else:
        group, f, coefficient = q, H[t], -prod(t-x for x in r)
    f2 = mul(f, f)
    for x in group:
        if x != t:
            f2 = mul(f2, [-x, 1])
    assert len(f2) == 8
    for k in range(8):
        polys.append([pull(i, j, t, k) for i, j, _ in s7]+[coefficient*f2[k]])
rho, G = rat_solve(polys, 36)
assert rho == rank_mod(polys) == 36
print("restriction rank", rho, "coefficients mod 1009", list(map(mod, G)))

s16 = {e: i for i, e in enumerate(powers(16))}
jac = []
for j in range(3):
    for beta in powers(10):
        row = [0]*len(s16)
        for alpha, c in zip(s7, G):
            if alpha[j]:
                e = tuple(alpha[k]+beta[k]-(j == k) for k in range(3))
                row[s16[e]] += mod(c)*alpha[j]
        jac.append(row)
rho = rank_mod(jac)
assert len(jac) == 198 and rho == len(s16) == 153
print("Macaulay Jacobian map", len(jac), "->", len(s16), "rank", rho)
print("PASS exact rational contact equations, full support, simple residual roots, smooth septic")
