"""Jacobian pencils and second derivatives at simultaneous-product gates.

The declared prime field computations use python-flint. See
BLOCK-COMPENSATION.md for degree bounds and lifting to the reals.
"""

from flint import nmod_mat, nmod_poly

from canonical_layers import charts

p = 257
x = nmod_poly([0, 1], p)
half = (p + 1) // 2


def model(name, mark, atom, seed=1):
    labels = [1]
    ops = []
    param = []

    def fresh():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        param.append(seed % p)
        return len(param) - 1

    def line(a, special=False):
        return (
            None if special else labels.index(a),
            [
                (i, fresh())
                for i, u in enumerate(labels)
                if u < a and not (special and u == atom)
            ],
        )

    for ai, (a, b) in enumerate(charts[name], 1):
        t = a + b
        minus = None
        if t in labels:
            minus = labels.index(t)
            t = max(
                a + max([0] + [u for u in labels if u < b]),
                b + max([0] + [u for u in labels if u < a]),
            )
        L = line(a)
        R = line(b, ai == mark)
        if ai == 2:
            # replace raw Q by X^4+t X^3
            param.pop()
            L = (1, [])
            R = (1, [(0, len(param) - 1)])
        ops.append((L, R, minus, ai == mark))
        labels.append(t)

    def readouts():
        return [fresh() for _ in labels]

    out = readouts()
    const = fresh()
    T = fresh()
    param[T] = 0
    return labels, ops, out, const, T, atom, param


def jac(data):
    _labels, ops, out, const, T, atom, params = data
    R = [x**0 * params[j] for j in out]
    B = [x * 0 for _ in params]
    B[const] = x**0
    V = [x]
    trace = []
    h = x if atom == 1 else x**2 + x * (params[0] * half % p)

    def line(L):
        i, ts = L
        y = x * 0 if i is None else V[i]
        for j, t in ts:
            y = y + V[j] * params[t]
        return y

    for F, G, minus, marked in ops:
        u, v = line(F), line(G)
        z = u * u - 2 * h * v if marked else u * v
        if minus is not None:
            z -= V[minus]
        V.append(z)
        trace.append((u, v, F, G, minus, marked))
    for k in reversed(range(len(trace))):
        w = R[k + 1]
        u, v, F, G, minus, marked = trace[k]
        if minus is not None:
            R[minus] -= w
        for (i, L), d in ((F, 2 * u if marked else v), (G, -2 * h if marked else u)):
            H = d * w
            if i is not None:
                R[i] += H
            for j, t in L:
                R[j] += H * params[t]
                B[t] += V[j] * H
        if marked:
            B[T] -= w * v * v
            if atom == 2:
                B[0] -= w * v * x
    for i, t in enumerate(out):
        B[t] = V[i]
    return B


def tangent(data, control=2):
    labels, _ops, out, const, T, _atom, param = data
    r = labels[-1]
    b = out[control]
    param[b] = 0
    A = jac(data)
    param[b] = 1
    D = [v - u for u, v in zip(A, jac(data))]

    def mat(P):
        return nmod_mat([[int(q[i]) for q in P] for i in range(r + 1)], p)

    perm = [T, const] + out + list(range(out[0]))
    M = mat([A[i] for i in perm])
    assert M.rank() == r + 1
    E, k = M.rref()
    I = [perm[next(j for j in range(E.ncols()) if E[i, j])] for i in range(k)]
    assert T in I and b in I and const in I and set(out) <= set(I)
    M = mat([A[i] for i in I])
    Z = mat([D[i] for i in I])
    print(
        data[0][-1],
        "control",
        control,
        "pencil rank",
        Z.rank(),
        "fixed",
        sorted(set(perm) - set(I)),
    )
    return I, M, Z


def jet2(data, dd):
    _labels, ops, out, const, T, atom, param = data
    z = x * 0

    def constline(r):
        return [r, z, z]

    def add(a, b, v=1):
        return [a[i] + v * b[i] for i in range(3)]

    def prod(a, b):
        return [sum((a[j] * b[i - j] for j in range(i + 1)), z) for i in range(3)]

    def scale(q, t):
        return [q[i] * param[t] + (q[i - 1] * dd[t] if i else z) for i in range(3)]

    V = [constline(x)]

    def line(l):
        i, ts = l
        y = V[i] if i is not None else constline(z)
        for j, t in ts:
            y = add(y, scale(V[j], t))
        return y

    atom0 = (
        constline(x)
        if atom == 1
        else add(constline(x * x), scale(constline(x), 0), half)
    )
    for F, G, minus, marked in ops:
        u, v = line(F), line(G)
        if marked:
            w = add(add(prod(u, u), prod(atom0, v), -2), scale(prod(v, v), T), -1)
        else:
            w = prod(u, v)
        if minus is not None:
            w = add(w, V[minus], -1)
        V.append(w)
    C = scale(constline(x**0), const)
    for i, j in enumerate(out):
        C = add(C, scale(V[i], j))
    return C


def interp(xs, ys):
    n = len(xs)
    M = nmod_mat([[pow(i, j, p) for j in range(n)] for i in xs], p)
    A = M.solve(nmod_mat(ys, p)).transpose()
    return [nmod_poly(row, p) for row in A.tolist()]


def witness(name, mark, atom, control, seed=3, target=3):
    data = model(name, mark, atom, seed)
    labels, _ops, out, _const, T, _, param = data
    r = labels[-1]
    tmp = tangent(data, control)
    I, A, B = tmp
    b = out[control]
    xs = []
    Ys = []
    n = 1 if control == 2 else labels[control]
    for i in range(p):
        param[b] = i
        J = A + B * i
        det = int(J.det())
        if not det:
            continue
        C = J.inv() * det
        row = [int(C[0, j]) for j in range(r + 1)]
        dd = [0] * len(param)
        for j, k in enumerate(I):
            dd[k] = int(C[j, target])
        g = jet2(data, dd)
        assert g[1] == x**target * det
        h = sum(int(g[2][j]) * row[j] for j in range(r + 1)) % p
        xs.append(i)
        Ys.append([det, dd[T], h])
        if len(xs) == 3 * n + 2:
            break
    assert len(xs) == 3 * n + 2
    D, U, Z = interp(xs, Ys)
    print(name, "det", D, "U mod det", U % D, "T mod det", Z % D)
    expected = {"7": 5, "12": 3}.get(name, 1)
    assert D.degree() == expected and D.gcd(D.derivative() * U * Z).degree() == 0
    assert T == len(param) - 1 and not param[T] and not any(K > r for K in labels)
    return True


choices = [
    ("7", 5, 1, 4),
    ("8", 6, 1, 2),
    ("9", 7, 2, 2),
    ("10", 8, 1, 2),
    ("11I", 9, 2, 2),
    ("11II", 9, 1, 2),
    ("12", 6, 1, 3),
]
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for a in choices:
        witness(*a)
    print("PASS")
