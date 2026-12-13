"""Finite algebra checks for SMALL-POSITIVE-OVERLAP.md.

Run python -B verify_o8_small_overlap.py. Only the standard library is used.
These are tests of finite inequalities and prescribed pairs of states.
They do not prove the passage estimates, a tail event or its probability.
"""

from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import product

getcontext().prec = 80


def check_cone_bounds():
    """Worst bounds from (10), including an exactly vanishing component."""
    count = 0
    for c, C in product([F(1), F(1, 4)], [F(1), F(3), F(16)]):
        eps = c / (4 * C)
        c13 = c / 2
        cutoff = 4 * C / (eps * c13)
        for P in (F(1024), F(2**20)):
            for shared in (0, 1):
                heights = (P**-5, P**-3, 1, P) if shared else (F(0),)
                for height, ratio in product(heights, (1, 4, 100)):
                    T = (height + P**-3) / P**3
                    overlap = shared * cutoff * ratio * T
                    choices = (F(0), P**-12, P**-4, F(1))
                    for a, b in product(choices, repeat=2):
                        if a == b == 0:
                            continue
                        q = eps * P**2 * a
                        # In (10), the constant multiplying T already includes
                        # the use of the separate joint bound on q.
                        lower = c * (P**2 * a + overlap * b) - C * (
                            a + q + shared * T * (a + b)
                        )
                        upper = C * (a + q + shared * P**2 * T * (a + b))
                        assert lower >= c13 * (P**2 * a + overlap * b)
                        assert upper <= eps * (P / 2) ** 2 * lower
                        if not shared and a == 0:
                            assert upper == lower == 0
                        count += 1
    return count


def check_core_transitions():
    """Rank and height bookkeeping, including singleton and adjacent cores."""
    # L = outside the absolute threshold. U = unmarked-size, below delta.
    # B = boundary. X = at or above alpha. I = interior, below alpha.
    count = 0
    for length in range(1, 8):
        for middle in product("LUBIX", repeat=length):
            word = ("L",) + middle + ("L",)
            if any(
                ((a in "IX" and b in "LU") or (a in "LU" and b in "IX"))
                for a, b in zip(word, word[1:])
            ):
                continue
            inside = [False] * len(word)
            left = 0
            for right, char in enumerate(word[1:], 1):
                if char != "L":
                    continue
                if "X" in word[left:right]:
                    for i in range(left + 1, right):
                        inside[i] = word[i] in "BIX"
                left = right
            mode = "line"
            for i in range(len(word) - 1):
                if not inside[i]:
                    assert mode == "line" and word[i] != "X"
                elif not inside[i - 1]:
                    assert mode == "line" and word[i] == "B"
                    mode = "sign" if inside[i + 1] else "line"
                elif not inside[i + 1]:
                    assert mode == "sign" and word[i] == "B"
                    mode = "line"
                else:
                    assert mode == "sign"
            assert mode == "line"
            count += 1
    return count


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), D(0))


def norm(x):
    return dot(x, x).sqrt()


def sub(x, y):
    return [a - b for a, b in zip(x, y)]


def mean(x, y):
    return (x + y) / 2


def state(L, a, u, eta):
    weights = []
    grad_a = [D(0), D(0)]
    grad_u = [[D(0)] * 3 for _ in a]
    for p, c in product(range(L + 1), range(1, L + 1)):
        if p == c:
            continue
        x = [D(1), D(p), D(c)]
        y = 1 if c > p else -1
        raw = [dot(row, x) for row in u]
        assert all(t != 0 for t in raw)
        z = [max(t, D(0)) for t in raw]
        m = y * dot(a, z)
        omega = D(1) / (L * L)
        beta = omega / (1 + m.exp())
        H = beta * (1 - beta / omega)
        weights.append((x, y, z, m, beta, H))
        for i in (0, 1):
            if z[i] > 0:
                grad_a[i] += beta * y * z[i]
                for j in range(3):
                    grad_u[i][j] += beta * y * a[i] * x[j]
    ap = [x + eta * v for x, v in zip(a, grad_a)]
    up = [[x + eta * v for x, v in zip(row, g)] for row, g in zip(u, grad_u)]
    return weights, ap, up


def check_secants():
    """High-precision actual one-step updates in five overlap regimes."""
    count = 0
    outside = 0
    S = D(10**5)
    eta = D("0.01")
    for L, kind, sign, orient in product(
        (4, 5, 8), ("none", "small", "larger", "ordinary", "rank1"), (-1, 1), (-1, 1)
    ):
        a = [D("0.1") / S, sign * D("0.25") / S]
        u = [[D("1.5") * S, -S, D(0)]]
        u.append(
            {
                "none": [-D("1.5") * S, S, D(0)],
                "small": [-S + 100 * S**-3, S, D(0)],
                "larger": [-S + 1000000 * S**-3, S, D(0)],
                "ordinary": [-D("0.75") * S, S, D(0)],
                "rank1": [3 * S, -2 * S, 1 / S],
            }[kind]
        )
        inputs, ap, up = state(L, a, u, eta)
        P = max(max(row[2]) for row in inputs)
        for p0, p1 in product([D(0), S**-4, D("0.25"), D(1)], repeat=2):
            if max(p0, p1) == 0:
                continue
            p = [p0 / (1000 * S), p1 / (1000 * S)]
            q = []
            for i in (0, 1):
                budget = min(norm(p) / P**2, D("0.0001") * P**2 * p[i])
                q.append([orient * (-1) ** (i + j) * budget / 4 for j in range(3)])
            aa = [x + y for x, y in zip(a, p)]
            uu = [[x + y for x, y in zip(row, h)] for row, h in zip(u, q)]
            inputs2, ap2, up2 = state(L, aa, uu, eta)
            pred_a, pred_u = p[:], [row[:] for row in q]
            cross = D(0)
            M12 = D(0)
            shared_max = D(0)
            for row0, row1 in zip(inputs, inputs2):
                x, y, z, m, beta, H = row0
                _, _, zz, mm, bb, _ = row1
                assert all((r > 0) == (s > 0) for r, s in zip(z, zz))
                zbar = [mean(r, s) for r, s in zip(z, zz)]
                abar = [mean(r, s) for r, s in zip(a, aa)]
                dz = [dot(q[i], x) if z[i] else D(0) for i in (0, 1)]
                dm = y * (dot(p, zbar) + dot(abar, dz))
                assert abs(dm - (mm - m)) < D("1e-65")
                kappa = (beta - bb) / (mm - m) if mm != m else H
                cross += kappa * zbar[0] * zbar[1]
                M12 += H * z[0] * z[1]
                if z[0] * z[1]:
                    shared_max = max(shared_max, *z)
                for i in (0, 1):
                    pred_a[i] += eta * y * (mean(beta, bb) * dz[i] - kappa * dm * zbar[i])
                    if z[i] > 0:
                        for h in range(3):
                            pred_u[i][h] += eta * y * x[h] * (
                                mean(beta, bb) * p[i] - kappa * dm * abar[i]
                            )
            dp = sub(ap2, ap)
            dq = [sub(right, left) for right, left in zip(up2, up)]
            assert norm(sub(pred_a, dp)) < D("1e-60")
            assert all(norm(sub(pred_u[i], dq[i])) < D("1e-60") for i in (0, 1))
            assert (cross == 0) == (M12 == 0) == (kind == "none")
            if kind == "small":
                assert 0 < M12 * P**3 / (shared_max + P**-3) < D("1e7")
            assert all(x <= 0 for x in dp)
            assert norm(dp) > P**2 * norm(p) * D("1e-7")
            # A sample componentwise tolerance, not the theorem's implicit
            # constant. The smallest positive overlaps can violate it even
            # on a boundary ray with exactly one initial nonzero difference.
            in_cone = all(norm(dq[i]) <= D("0.0001") * P**2 * abs(dp[i]) for i in (0, 1))
            if not in_cone:
                assert kind == "small"
                outside += 1
            count += 1
    assert 0 < outside < count // 5
    return count, outside


if __name__ == "__main__":
    print("rational cone bounds:", check_cone_bounds())
    print("finite transition words:", check_core_transitions())
    pairs, exceptions = check_secants()
    print("80-digit secants:", pairs)
    print("small-overlap pairs outside sample component bound:", exceptions)
