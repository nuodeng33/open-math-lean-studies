"""Exact zero-output, imbalance and endpoint checks plus logistic examples."""
from itertools import product
from fractions import Fraction as Q
from verify_o8_moving_direction import mp, M, data, evaluate, norm


def square(v):
    return sum(x*x for x in v)


def dot(x, y):
    return sum(u*v for u, v in zip(x, y, strict=True))


def zero_rows():
    count = axes = same = 0
    eta = Q(1, 100)
    B = 9
    for a in product(range(-3, 4), repeat=2):
        if not any(a):
            continue
        for height in product(range(-2, 5), repeat=2):
            z = [max(t, 0) for t in height]
            if dot(z, a):
                continue
            for sign in (-1, 1):
                for ties in product((0, 1), repeat=2):
                    X = (1, 1, 2) if sign > 0 else (1, 2, 1)
                    g = [sign*Q(3, 5)*v for v in z]
                    assert dot(a, g) == 0
                    new = [t+eta*d for t, d in zip(a, g)]
                    assert square(new) == square(a)+eta**2*square(g)
                    if a[0]*a[1] > 0:
                        assert tuple(new) == a
                        same += 1
                    elif not a[0]*a[1]:
                        assert all(not t or v == t for t, v in zip(a, new))
                        axes += 1
                    elif new[0]*new[1] <= 0:
                        assert all(t*v >= 0 for t, v in zip(a, new))
                    gain = 0
                    for j, t in enumerate(height):
                        active = t > 0 or (t == 0 and ties[j])
                        h = [sign*Q(3, 5)*x*active for x in X]
                        u = [t, 0, 0]
                        du = [eta*a[j]*x for x in h]
                        v = [x+y for x, y in zip(u, du)]
                        assert g[j] == dot(u, h)
                        assert square(v)-new[j]**2 >= ((1-eta**2*square(h))
                                                       *(square(u)-a[j]**2))
                        assert square(du) <= eta**2*a[j]**2*B**2
                        gain += square(v)-square(u)-square(du)
                    assert gain == 0
                    count += 1
    assert axes and same
    return count


def terminal():
    # Verify absorption coefficients, including the last extra D entry.
    count = 0
    for N in range(2, 12):
        for T in range(N+1, 91):
            e = N*((T-1)//N)
            assert e+1 <= T and T-e+1 <= N+1
            mult = [0]*(T+1)
            for start in range(0, e, N):
                for j in range(start, start+N+1):
                    mult[j] += 1
            assert max(mult) == 2 or e == N
            assert min(mult[:e+1]) == 1 and not any(mult[e+1:])
            count += 1
    return count


def logistic():
    count = 0
    for L, eta in product((4, 5), [M(".0005"), M(".03"), M(".2")]):
        rows = data(L)
        th = mp.matrix(list(map(M, [".2", "-.1", "3", "1", "-.4", "-.8", "-.3", "2"])))
        for _ in range(10):
            t, z, f, g, _, beta = evaluate(th, 2, rows, eta)
            _, Z, F, G, _, b = evaluate(t, 2, rows, eta)
            r = mp.matrix([y*v for (_, y, _), v in zip(rows, beta)])
            R = mp.matrix([y*v for (_, y, _), v in zip(rows, b)])
            da = t[:2, :]-th[:2, :]
            dz = Z-z
            value = mp.fdot(r-R, F-f)
            parts = (mp.fdot(g-G, da) + mp.fdot(R, dz*da)
                     + mp.fdot(r-R, dz*t[:2, :]))
            assert abs(value-parts) < M("1e-80")
            assert value >= -M("1e-80")
            assert norm(F-f-Z*da-dz*th[:2, :]) < M("1e-80")
            assert norm(F-f-z*da-dz*t[:2, :]) < M("1e-80")
            th = t
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(f"PASS {zero_rows()} exact scaled updates, {terminal()} endpoint counts, "
          f"{logistic()} logit difference checks at {mp.dps} digits")
