"""S0 independence and index at the far ends; pass a path to the pinned synthesis."""

import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")
up = Path(sys.argv[1]).resolve()
sys.path[:0] = [str(up), str(up.parent / "a_exchange" / "boundary_chart")]
import a_index_zero as s
from flint import fmpq as Q


def test():
    slots = (7, 22, 24, 25, 27)
    assert [str(s.names[j]) for j in slots] == ["S0", "R3", "R5", "R6", "R8"]
    for h in [s.N, s.M, s.F, s.G, s.E, s.Y]:
        assert all(s.names[j] not in h.free_symbols for j in slots)
    for h in [*s.gg.eqs, s.pp, s.qq, s.dd, s.bb, s.Mer, s.Aer, s.Ber]:
        assert all(not h.derivative(j) for j in slots)
    print("I_A - Z9 independent of S0 and all four low slots.")
    pt = s.buildpt(dict(enumerate(s.sample, 7)))
    idx, v = s.total(pt)
    assert idx == 0 and v[-1] == -1
    for sign in (1, -1):
        n = sign * 10**28
        pt.update({7: Q(n), 22: Q(10**42), 24: Q(3 * n), 25: Q(2 * n), 27: Q(n)})
        idx, v = s.total(pt)
        print("s,R3,R5,R6,R8", *(pt[i] for i in slots), "I_A,Z9", idx, v[-1])
        assert v[-1] == -sign and idx == 1 - sign
    r10 = Q(17, 20) - Q(3, 4)
    r11 = Q(17 * 19, 20 * 22) - Q(5, 8)
    assert r10 == Q(1, 10) and r11 == Q(6, 55)
    assert 3 * (4 * r11 - 2 * r10) ** 2 - 50 * r10**2 < 0
    # Rows are 0:30, last four source coordinates E4,E2,E1,E0.
    order = [j for j in range(31) if j not in (0, 1, 2, 4)] + [4, 2, 1, 0]
    assert sum(x > y for i, x in enumerate(order) for y in order[i + 1 :]) % 2 == 1
    assert sum(j % 2 for j in order[:-4]) == 14
    print("Large-root ratios and orientation checks passed.")


if __name__ == "__main__":
    test()
