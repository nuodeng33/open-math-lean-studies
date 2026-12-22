"""Both signs of the cubic remainder at degree 32."""

import sys

from quartic_power44 import BASE, check, compiled, grid


def main(trap):
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = [
        list(map(int, row.split()))
        for row in (BASE / "qface32.txt").read_text(encoding="ascii").splitlines()
    ]
    assert all(len(a) == 29 and a[9] != 0 for a in data)
    with compiled("quartic_power32.cpp", trap) as lib:
        for sign in (1, -1):
            lines = [a for a in data if sign * a[9] > 0]
            grid(lines)
            for k in range(5):
                boxes = [v for v in lines if v[0] == k]
                values = [check(lib, 24, v) for v in boxes]
                print(
                    "sign",
                    sign,
                    "face",
                    k,
                    "count",
                    len(boxes),
                    "max ratio per billion",
                    max(v[0] for _, v in values),
                    "minimum h,v margins in units of 2^-50",
                    min(v[1] for _, v in values),
                    min(v[2] for _, v in values),
                    flush=True,
                )
    print("all", len(data), "integer tests passed")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--trap"]):
        raise RuntimeError("optional argument --trap")
    main(bool(sys.argv[1:]))
