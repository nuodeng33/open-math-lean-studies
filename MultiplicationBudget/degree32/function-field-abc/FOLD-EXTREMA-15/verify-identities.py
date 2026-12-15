"""Exact polynomial checks for the two sweeps. No floating point inputs."""
from sympy import Integer, Rational, Symbol, diff, expand, symbols

u, z = symbols("u z")
half = Rational(1, 2)
E = {0, 1, 2, 4}
W = sorted({*range(7), 8})
H = [23, *range(25, 31)]


def poly(name, support):
    return {i: Symbol(name + str(i)) for i in support}


def add(*args):
    result = {}
    for f in args:
        for i, c in f.items():
            result[i] = result.get(i, 0) + c
    return result


def times(t, f):
    return {i: t * c for i, c in f.items()}


def product(f, g):
    result = {}
    for i, a in f.items():
        for j, b in g.items():
            result[i + j] = result.get(i + j, 0) + a * b
    return result


def square(f):
    return product(f, f)


def minus(f, g):
    return add(f, times(-1, g))


def check(f, g, slots):
    for i in slots:
        assert expand(f.get(i, 0) - g.get(i, 0)) == 0, i


def sweep(M, N):
    return add(square(add(M, times(u * z * half, minus(N, M)))),
               times(1 - u, minus(Y, square(M))))


S = {16: Integer(1), **poly("S", range(15))}
R = poly("R", set(range(16)) - E)
Y = add(square(S), R)
a, b = poly("a", W), poly("b", W)
M, N = add(S, a), add(S, b)
G = sweep(M, N)
Grev = sweep(N, M)
check(G, Y, H)
check({i: f.subs(z, 1) for i, f in G.items()},
      {i: f.subs(z, 1) for i, f in Grev.items()}, range(33))
Vii, Vij = minus(square(M), Y), minus(product(M, N), Y)
check(G, add(Y, times(u * (1 - z), Vii), times(u * z, Vij),
             times((u * z * half) ** 2, square(minus(M, N)))), range(33))
ds = add(times(half, add(a, b)), {0: a[8] * b[8] * half})
dr = minus(minus(product(a, b), times(a[8] * b[8], S)), R)
check(Vij, add(times(2, product(S, ds)), dr), range(33))
assert dr[15] == -R[15]
h = add(times(1 - z * half, a), times(z * half, b))
Snew = add(S, times(u, h),
           {0: u * (1 - u) * half * a[8] * ((1 - z) * a[8] + z * b[8])})
Rnew = minus(G, square(Snew))
check(Rnew, {15: (1 - u) * R[15]}, range(15, 33))
assert expand(G[24] - Y[24] - 2 * u * h[8]) == 0
print("sweep, endpoint swap, dS/dR, exact tau and Y24: OK")

# Differentiating the center penalty on either sign of one nonzero slot.
x, rest, T = symbols("x rest T", positive=True)
for i in [3, *range(5, 23)]:
    w = 32 - i
    p = Rational(180, w)
    D0 = (rest + x**p) ** Rational(1, 20)
    assert (diff(D0, x) / D0 - 9 * x**(p - 1) / (w * (rest + x**p))).simplify() == 0
    assert p > 1 and Rational(9, w) <= Rational(9, 10)
r = (1 + T**2) ** half
assert (T * diff(r, T) - r + 1 / r).simplify() == 0
print("weighted penalty derivatives and exponents: OK")
