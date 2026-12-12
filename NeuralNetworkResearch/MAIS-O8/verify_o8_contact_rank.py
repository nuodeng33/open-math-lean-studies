"""Exact finite checks of contact rank obstructions. Only standard libraries."""
from itertools import product

P = 1000000007


def mat(*rows):
    return tuple(tuple(x % P for x in row) for row in rows)


def inv(x):
    return pow(x, -1, P)


def rat(a, b):
    return (a * inv(b)) % P


def mm(A, B):
    columns = list(zip(*B))
    return mat(*([sum(a*b for a, b in zip(row, col, strict=True))
                  for col in columns] for row in A))


def rank(rows):
    A = [list(row) for row in rows]
    i = 0
    for j in range(len(A[0])):
        idx = next((u for u in range(i, len(A)) if A[u][j] % P), None)
        if idx is None:
            continue
        A[idx], A[i] = A[i], A[idx]
        z = inv(A[i][j])
        for k in range(i+1, len(A)):
            c = z*A[k][j] % P
            A[k] = [(a-c*b) % P for a, b in zip(A[k], A[i], strict=True)]
        i += 1
    return i


I = mat(*([int(i == j) for j in range(6)] for i in range(6)))
H = I[4]


def step(t, r, u, s, q):
    a, c, b = 1184*r*r, 4273*r*u, 19803*u*u
    return mat([1-t*a, -t*c, -t, 0, -t*s*rat(5, 2), 0],
               [-t*c, 1-t*b, 0, -t, 0, 21*t*q],
               [-t*rat(517, 2), 0, 1, 0, 0, 0],
               [0, -t*rat(2090, 3), 0, 1, 0, 0],
               [-t*s, 0, 0, 0, 1, 0],
               [0, t*q, 0, 0, 0, 1])


def loop_rank(M):
    rows = [H]
    for _ in range(5):
        rows.append(mm([rows[-1]], M)[0])
    return rank(rows)


def check():
    t, r, u = inv(10**6), inv(8), inv(16)
    J = mat(*([(-1 if i == 4 else 1)*x for x in row]
              for i, row in enumerate(I)))
    W = [1]
    cases = clusters = 0
    for power in range(1, 6):
        W = W+[-x for x in W]
        for phases, offset in product(product((1, -1), repeat=3), range(3)):
            signs = [a*b for a in phases for b in W]
            block = I
            for i, s in enumerate(signs):
                q = rat(2 if (i+offset) % 3 == 0 else -1, 3)
                block = mm(step(t, r, u, s, q), block)
            other = mm(J, mm(block, J))
            assert loop_rank(block) == 6
            cases += 1
            for choices in product((block, other), repeat=5):
                rows, current = [H], I
                for M in choices:
                    current = mm(M, current)
                    rows.append(current[4])
                assert rank(rows) == 6
                clusters += 1
    # Constant odd mask leaves a nonzero stationary combination in (F,Z).
    assert loop_rank(step(t, r, u, 1, rat(2, 3))) < 6
    print("full-rank loop descriptions", cases)
    print("full-rank six-contact descriptions", clusters)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
