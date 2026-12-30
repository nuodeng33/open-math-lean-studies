"""SpinGain 79-80. Full constant and two-form tables over Q[t]."""
from sg_exterior import (
    D, EPS, F, M, P, W, ax, clean, coeff, inner, low, merge, prime16,
    reflection, scale, shift, sumof,
)


def polmul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] = out.get(i+j, 0) + x*y
    return clean(out)


def check():
    A = {0: 1, 4: 28, 8: 198, 12: 28, 16: 1}
    C = {2: -9, 4: 14, 6: -119, 8: 228, 10: -119, 12: 14, 14: -9}
    H = {k*2: c for k, c in enumerate([1, F(7, 2), F(35, 2), 42, 42,
                                       F(35, 2), F(7, 2), 1])}
    V = [reflection(m) for m in M]
    assert inner(W, W) == A
    weights = [F(9, 64)*e for e in EPS]
    assert sumof(*(scale(c, inner(m, v)) for c, m, v in zip(weights, M, V))) == C
    assert coeff(low(W, W), D) == prime16(A)
    assert coeff(merge(*[(c, low(m, v)) for c, m, v in zip(weights, M, V)]), D) == prime16(C)
    for p, m, v in zip(P, M, V):
        assert not inner(m, W) and not inner(W, v)
        target = ax(p, 1, shift(reflection(p), 16))
        assert coeff(merge((1, low(m, W)), (1, low(W, v))), target) == H
    der = ax(polmul(prime16(C), A), -1, polmul(prime16(A), C))
    assert der[1] == F(-9, 8)
    assert sum(abs(v)*F(1, 10)**(k-1) for k, v in der.items() if k > 1) < F(1, 8)
    print("79-80 PASS. Constant terms, all two-forms, derivative sign.")


if __name__ == "__main__":
    check()
