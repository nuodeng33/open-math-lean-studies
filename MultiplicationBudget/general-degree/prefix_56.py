"""Fixed-prefix variations across the 32 dominant histories."""

import numpy as np
from flint import nmod_mat as Mat

from eight_flags import HALF, PLANE, ROOT, dp, histories, root_gap

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009


def mat(q):
    return Mat(q.tolist() if isinstance(q, np.ndarray) else q, p)


def arr(A):
    return np.array(A.tolist(), dtype=np.int64)


class D:
    """Evaluate values and all raw-parameter derivatives on the same 57 points."""

    def __init__(self, val, der=None):
        self.val = val
        self.der = der if der is not None else np.zeros((0, 57), dtype=np.int64)

    def __pow__(self, n):
        return D(np.array([pow(int(v), n, p) for v in self.val], dtype=np.int64))

    def op(self, b, sign, pro):
        if not isinstance(b, D):
            b = D(b)
        n = max(len(self.der), len(b.der))
        x = np.zeros((n, 57), dtype=np.int64)
        x[: len(self.der)] = self.der * b.val if pro else self.der
        x[: len(b.der)] += b.der * self.val if pro else sign * b.der
        return D((self.val * b.val if pro else self.val + sign * b.val) % p, x % p)

    def __add__(self, b):
        return self.op(b, 1, False)

    __radd__ = __add__

    def __sub__(self, b):
        return self.op(b, -1, False)

    def __mul__(self, b):
        return self.op(b, 0, True)

    __rmul__ = __mul__


def ith(path, head, tail, free=4, replace=None):
    # Raw straight-line graph and forced sums as in eight_flags.evaluate.
    indices = []

    def parameter():
        nonlocal head
        head = head * 48271 % 2147483647
        n = len(indices)
        dx = np.zeros((n + 1, 57), dtype=np.int64)
        dx[n] = 1
        indices.append(n)
        return D(replace.get(n, head % p) if replace else head % p, dx)

    def poly(A):
        return sum(W[k] * v for k, v in A.items())

    def inputs(a):
        return {a: 1, **{j: parameter() for j in W if j < a}}

    W = {1: D(np.arange(57, dtype=np.int64))}
    originals = {}
    saves = {}
    for i, (a, b, z) in enumerate(path):
        if i == free:
            head = tail
            saves[-1] = len(indices)
        t = a + b
        A, B = inputs(a), inputs(b)
        if z == t:
            W[z] = poly(A) * poly(B)
            originals[t] = (A, B)
        else:
            F, G = originals[t]
            h = max(j for j in W if j < a)
            if z < max(h + b, a + max(j for j in W if j < b)):
                for j in sorted(W, reverse=True):
                    if j < a and j + a > z:
                        B[j] = F[j] + G[j] - A[j]
                        if j + a == 2 * h:
                            B[j] = B[j] + F[h] * G[h] - A[h] * B[h]
            W[z] = poly(A) * poly(B) - W[t]
        saves[i + 1] = list(W)
    Y = parameter() + poly({i: parameter() for i in W})
    return W, saves, Y


def pivots(q):
    M0, rank = q.rref()
    return [int(np.nonzero(row)[0][0]) for row in arr(M0)[:rank]]


inter = arr(mat([[pow(i, j, p) for j in range(57)] for i in range(57)]).inv())


def space(W, W0, n):
    ids = [0] + W0
    vals = (
        inter
        @ np.array(
            [np.ones(57, dtype=np.int64)] + [W[i].val for i in W0], dtype=np.int64
        ).T
        % p
    )
    piv = arr(mat(vals[ids]).inv())
    # Project moving generator differentials modulo the fixed prefix.
    vals = vals @ piv % p
    jac = []
    for i in W0:
        a = W[i]
        if len(a.der):
            v = inter @ a.der.T % p
            st = (v - vals @ v[ids]) % p
            jac += np.pad(st[:i], ((0, 0), (0, n - len(a.der)))).tolist()
    J = mat(jac)
    rows = pivots(J.transpose())
    return np.array(jac)[rows]


def rank_test(path, free=4, center=False):
    # Every trial has identical controls through the chosen gate.
    vals = []
    for j in range(12):
        W, saves, Y = ith(path, 42, 271 + 4829 * j, free)
        if center:
            # Solve the single affine condition of centering using a suffix slot.
            J0 = inter @ Y.der.T % p
            c0 = int((inter @ Y.val)[55]) % p
            pivot = next(k for k in range(saves[-1], J0.shape[1]) if J0[55, k])
            # One slot on the product of two twelves or on a fourteen.
            # It has no effect on the leading coefficient.
            assert (
                pivot
                == {(12, 12, 24): 11, (12, 2, 14): 15, (7, 7, 14): 11, (9, 5, 14): 15}[
                    path[4]
                ]
            )
            assert not J0[56, pivot]
            seed = 271 + 4829 * j
            for _ in range(pivot - saves[-1] + 1):
                seed = seed * 48271 % 2147483647
            repl = (seed - c0 * pow(int(J0[55, pivot]), -1, p)) % p
            W, saves, Y = ith(path, 42, 271 + 4829 * j, free, {pivot: repl})
            assert (inter @ Y.val)[55] % p == 0
        if j == 0:
            U = space(W, saves[free], len(Y.der))
        if (inter @ Y.val)[56] % p == 0:
            continue
        co = inter @ Y.der.T % p
        piv = pivots(mat(co))
        if len(piv) != 57:
            continue
        M = mat(U[:, piv]) * mat(co[:, piv]).inv()
        assert (M * mat(co) - mat(U)).rank() == 0
        vals.append(arr(M))
    assert vals
    return U, vals


def subrank(vals, slots):
    return mat(np.column_stack([m[:, slots] for m in vals])).rank()


def paths():
    rows = dp.scan({8: 56}, 45000, verbose=False)
    paths = [q for row in rows for q in histories(row) if not root_gap(q, 56)]
    assert len(paths) == 57
    return {i: path for i, path in enumerate(paths, 1) if i not in ROOT | HALF | PLANE}


def main():
    group4 = {36, 38, 39, 40, 41, 42, 44, 46}
    group0 = {45, 47, 55, 57}
    dimensions = {
        (8, 12): 9,
        (8, 16): 10,
        (8, 10): 7,
        (6, 8): 6,
        (6, 10): 7,
        (6, 7): 5,
        (5, 10): 7,
        (5, 9): 6,
    }
    for i, path in paths().items():
        U, vals = rank_test(path)
        key = tuple(q[-1] for q in path[2:4])
        assert dimensions[key] == len(U)
        r = subrank(vals, [3])
        codim = 4 if i in group4 else 0 if i in group0 else len(U) if i == 35 else 1
        assert r == subrank(vals, list(range(27))) == len(U) - codim
        print(i, key, "dimension", len(U), "cubic", r, "through 26", r)
        if i in group0:
            Uc, vc = rank_test(path, center=True)
            rc = subrank(vc, [3])
            assert rc == subrank(vc, list(range(27))) == len(Uc) - int(i == 57)
            print(i, "centered rank", rc)
        if i == 35:
            assert subrank(vals, [27]) == 5
            U5, vals5 = rank_test(path, 5)
            assert len(U5) == 17 and subrank(vals5, list(range(27))) == 0
            assert subrank(vals5, [27]) == 12
            print("35 fifth space: 17, cubic 0. Row-27 ranks: 5,12")


if __name__ == "__main__":
    main()
