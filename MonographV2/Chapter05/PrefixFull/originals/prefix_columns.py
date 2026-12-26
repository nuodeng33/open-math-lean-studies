"""Independent coefficient Jacobians for the dimension of the first four spaces."""

from flint import nmod_mat, nmod_poly

# Pairs are register degrees. Equal heads repeated once store the difference.
init = ((1, 1), (2, 2))
sq = ((4, 4), (8, 4))
layer = ((4, 4), (8, 1)) + ((9, 9),) * 2 + ((18, 18),) * 2
witnesses = {
    (6, 32, 9): sq + ((12, 4), (16, 16)),
    (7, 44, 9): sq + ((12, 12),) * 2 + ((24, 20),),
    (8, 56, 5): ((4, 2), (6, 1), (7, 7), (14, 14), (14, 14), (28, 28)),
    (9, 72, 6): layer + ((36, 36),),
    (10, 88, 6): (
        (4, 2),
        (6, 2),
        (8, 8),
        (16, 16),
        (16, 16),
        (32, 32),
        (32, 32),
        (64, 24),
    ),
    (11, 108, 6): layer + ((36, 36),) * 2 + ((72, 36),),
}


def ranks(word, r, p):
    zero = nmod_poly([], p)
    seed = 1
    columns = 0
    basis = {1: (nmod_poly([0, 1], p), {})}
    first = {}

    def combine(keys, head=None):
        nonlocal columns, seed
        total, deriv = (zero, {}) if head is None else basis[head]
        deriv = dict(deriv)
        for i in keys:
            seed = 48271 * seed % 2147483647
            f, df = basis[i]
            coef = seed % p
            total = total + coef * f
            for j, value in df.items():
                deriv[j] = deriv.get(j, zero) + coef * value
            deriv[columns] = f
            columns += 1
        return total, deriv

    for gate, (a, b) in enumerate(word, 1):
        A, dA = combine(sorted(x for x in basis if x < a), a)
        B, dB = combine(sorted(x for x in basis if x < b), b)
        f = A * B
        df = {
            i: dA.get(i, zero) * B + A * dB.get(i, zero) for i in dA.keys() | dB.keys()
        }
        z = a + b
        if z in basis:
            assert first[z] == (a, b)
            H, dH = basis[z]
            f = f - H
            for i, val in dH.items():
                df[i] = df.get(i, zero) - val
            z = max(
                a + max(x for x in basis if x < b), b + max(x for x in basis if x < a)
            )
            assert z not in basis
        else:
            first[z] = (a, b)
        assert f.degree() <= z and all(g.degree() <= z for g in df.values())
        basis[z] = f, df
        if gate == 4:
            cut = columns
    assert max(basis) == r
    _, jac = combine(basis)
    jac[columns] = nmod_poly([1], p)

    def rank(start):
        return nmod_mat(
            [[int(jac[i][j]) for j in range(r + 1)] for i in range(start, columns + 1)],
            p,
        ).rank()

    return rank(0), rank(cut)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for (m, r, h), suffix in witnesses.items():
        word = init + suffix
        assert len(word) == m
        for p in (127, 257):
            total, tail = ranks(word, r, p)
            print(
                m,
                r,
                "mod",
                p,
                "ranks",
                total,
                tail,
                "prefix required by this minor at most",
                r + 1 - tail,
            )
            assert total == r + 1 and tail >= r + 1 - h
