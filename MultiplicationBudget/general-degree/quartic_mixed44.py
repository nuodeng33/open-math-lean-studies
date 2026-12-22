"""Third and second layer competition for degree 44."""

import json
from pathlib import Path

from flint import arb, ctx

from quartic_pair44 import face, tube


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ctx.prec = 140
    data = json.loads(
        Path(__file__).with_name("quartic-mixed44.json").read_text(encoding="ascii")
    )
    grid = 2**18
    total = 0
    for idx in range(3):
        last = -grid if idx == 0 else 0
        bound = []
        for mode, left, right, x in data:
            if mode != idx:
                continue
            assert left == last and left < right and len(x) == 39
            w = face(
                mode, arb(left + right) / (2 * grid), arb(right - left) / (2 * grid)
            )
            w[27], w[34] = w[34], w[27]
            bound.append(tube([arb(v) / 10**14 for v in x], w))
            last = right
        assert last == grid
        print(idx, len(bound), "max score", max(bound).str(7), flush=True)
        total += len(bound)
    assert total == len(data)
    print(total, "mixed intervals passed.")


if __name__ == "__main__":
    run()
