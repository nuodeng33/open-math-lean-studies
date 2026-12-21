"""Cross-check the coefficient and evaluation implementations of CUBIC-LINE."""

import inverse_jet as forward
import seven_head_jets as reverse


def check(z):
    n = len(z)
    p = forward.P
    assert p == reverse.P
    y = forward.data(z)[0]
    jac = [forward.jets(z, forward.X(i))[0] for i in range(n)]
    assert y[-2:] == [0, 1] and all(len(v) == n for v in jac)
    for x in range(n):
        powers = [pow(x, j, p) for j in range(n + 2)]
        value, row = reverse.frame(z, x)
        assert forward.dot(powers, y) == value
        assert [forward.dot(powers, v) for v in jac] == row
    print("degree", n + 1, "all", n, "values and", n * n, "Jacobian entries agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in (31, 43, 55):
        check(forward.newpoint(n))
    check(reverse.Z)
    print("PASS")
