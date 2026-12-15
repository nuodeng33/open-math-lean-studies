"""Exact value and first-derivative ranks for the 1155 joint outputs."""

from math import comb

from flint import nmod_mat
from joint import ONE, WITNESS, N, monomials, p, solve


def verify():
    mod, values = solve(WITNESS[14], 197, [1, 1, 2, 24, 43, 77, 142, 206, 659])
    keys = list(monomials(29))
    power = {(0, 0, 0): ONE}
    J = nmod_mat(4 * N, len(keys), p)
    for j, m in enumerate(keys):
        for a, e in enumerate(m):
            if not e:
                continue
            parent = list(m)
            parent[a] -= 1
            v = power[tuple(parent)]
            for i, u in enumerate((e * v).coeffs()):
                J[(a + 1) * N + i, j] = u
            if m not in power:
                power[m] = v * values[a] % mod
        for i, u in enumerate(power[m].coeffs()):
            J[i, j] = u
    assert J.nrows() == 4620 and J.ncols() == 4960
    R, h = J.rref(inplace=True)
    print("First jet rank in degree 29:", h, flush=True)
    assert h == 4620
    low = comb(31, 3)
    assert low == 4495 and all(R[i, i] == 1 for i in range(low))
    print("First jet rank in degree 28:", low)


if __name__ == "__main__":
    verify()
