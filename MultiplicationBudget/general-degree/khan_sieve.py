"""Finite integer sieve for m=10,...,13; no external dependencies.

See KHAN-SIEVE.md for the proof and attribution. Echelon degrees are
stored in decreasing order, with zero at the very end.
"""

START = (
    ((8, 4, 2, 1, 0), 2),
    ((6, 4, 2, 1, 0), 3),
    ((5, 4, 2, 1, 0), 4),
    ((6, 3, 2, 1, 0), 4),
    ((5, 3, 2, 1, 0), 5),
    ((4, 3, 2, 1, 0), 6),
)


def forced(D, i, j, z):
    """Lower coefficients forced in the degree D[j] operand."""
    return sum(D[i] + d > z and D[i] + d not in D for d in D[j + 1 : -1])


def test(m, r):
    K = m - 1
    budget = m * m + 1 - r
    states = 0

    def visit(D, e, prev):
        nonlocal states
        k = len(D) - 2
        h = sum(d > r for d in D)
        c = 2 * k + 2 - e - 2 * h
        need = r - K * K + h - c
        if e + h > budget or need > 2 * (K - k):
            return
        if need > 0 and (h or (D[h] * D[h] << need) > r * r):
            return
        states += 1
        for i, a in enumerate(D[:-1]):
            for j in range(i, len(D) - 1):
                b = D[j]
                if e + i + j + h > budget:
                    break
                y = a + b
                if k == K:
                    if a > r or (y > r and y not in D) or (y < r and r not in D):
                        continue
                    gain = 0
                    if prev[2] == D[0]:
                        if D[0] > r and y != D[0]:
                            continue
                        if (a, b, y) == prev:
                            if y == r:
                                gain = 2
                            elif y > r and a == b:
                                gain = 3
                    extra = max(forced(D, i, j, r), forced(D, j, i, r), gain)
                    if e + i + j + h + extra <= budget:
                        raise ArithmeticError((m, r, D, e, prev, a, b))
                    continue
                # Subsequent fees cannot increase c more than permitted
                # by the remaining growth of the largest low pivot.
                gap = need + i + j - 2
                if gap > 0 and (h or (D[h] * D[h] << gap) > r * r):
                    continue
                if y in D:
                    cap = a + D[2] if i == j == 1 else y - 1
                    choices = (z for z in range(3, cap + 1) if z not in D)
                else:
                    choices = (y,)
                for z in choices:
                    loss = i + j
                    if z < y:
                        loss += max(forced(D, i, j, z), forced(D, j, i, z))
                    free = z - sum(d < z for d in D)
                    loss = max(loss, 2 * k - free)
                    if e + loss + h > budget:
                        continue
                    visit(tuple(sorted((*D, z), reverse=True)), e + loss, (a, b, z))

    for D, e in START:
        visit(D, e, ())
    return states


if __name__ == "__main__":
    for m in range(10, 14):
        counts = [test(m, r) for r in range(m * (m - 1), m * m)]
        print("m", m, "retained prefixes per r", counts, "PASS", flush=True)
