from cubic_invariants import Q, S, X, chart, coeff, entries, nmod_mat, nmod_poly, p

if not __debug__:
    raise RuntimeError("enable assertions")


def chart_jacobian(seed, kind):
    z = [next(seed) for _ in range(31)]
    y = chart(z, kind)
    rows = []
    for j in range(31):
        r = coeff[0] * y
        for i in range(1, 12):
            t = z.copy()
            t[j] += i
            r += coeff[i] * chart(t, kind)
        rows.append([int(r[i]) for i in range(31)])
    J = nmod_mat(rows, p).transpose()
    return z, y, J


def compute(kind):
    z, y, J = chart_jacobian(entries(), kind)
    R = J.inv()

    def k(f):
        return sum(R[2, i] * f[i] for i in range(31))

    E = [Q, S, X]
    M = nmod_mat([[int(k(a * b)) for b in E] for a in E], p)
    assert k(X**3) and M.det()
    F0, F1 = [], []
    xs = []
    for num in range(15):
        u = y[32] * num
        d = (y[30] - 3 * u) / 2
        e0 = y[29] / 2
        w0 = (y[27] - y[30] * y[29] + 2 * d * e0) / 3
        m = k(X**5 + (u - d) * X**3)
        c = k(X**8 + u * X**6 + w0 * X**3)
        if num == 0:
            m0, c0 = m, c
        if num == 1:
            assert m * c0 - m0 * c
        if not m:
            continue
        v = -c / m
        w = w0 + (u - d) * v
        H = X**8 + u * X**6 + v * X**5 + w * X**3
        coefs = M.solve(nmod_mat([[-int(k(H * a))] for a in E], p))
        D = H + sum(coefs[i, 0] * E[i] for i in range(3))
        assert not k(D) and all(not k(a * D) for a in E)
        P = y // D
        s, t = P[22] / 2, P[21] / 2
        l = P[19] / 2 - s * t
        j = P[20] - s * s
        a = (P[18] - t * t - j * (s + u)) / 2
        b = (P[17] - 2 * s * l - j * (t + v)) / 2
        c = (P[15] - 2 * s * b - 2 * t * a - j * (l + w + s * v + t * u)) / 2
        T = X**12 + s * X**10 + t * X**9 + l * X**7 + a * X**6 + b * X**5 + c * X**3
        F0.append(k(D * D) * m * m)
        F1.append(k(T) * m**4)
        xs.append(num)

    def recover(values, limit):
        n = len(xs)
        A = nmod_mat([[pow(i, j, p) for j in range(n)] for i in xs], p)
        b = nmod_mat([[int(v)] for v in values], p)
        q = A.solve(b)
        result = nmod_poly([int(q[i, 0]) for i in range(n)], p)
        assert result.degree() <= limit
        return result

    f, g = recover(F0, 4), recover(F1, 8)
    print(kind, "J", J.det(), "M", M.det(), "f,g", f, g, "gcd", f.gcd(g))
    assert f.degree() == 4
    assert f.gcd(g) == (X - z[2] if kind == "C" else X**0)


if __name__ == "__main__":
    for kind in ("A", "B", "C"):
        compute(kind)
