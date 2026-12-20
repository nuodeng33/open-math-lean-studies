"""Independent integer replay of a saved six-product JSON circuit.
Run with Python 3.11+ and no third-party libraries.
"""

import json
from fractions import Fraction
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def integer(x):
    # Exact import of long coefficients without disabling the Python safety limit.
    s = x.removeprefix("-")
    assert s.isascii() and s.isdigit()
    ans = 0
    for i in range(0, len(s), 500):
        part = s[i : i + 500]
        ans = ans * 10 ** len(part) + int(part)
    return -ans if x.startswith("-") else ans


def parse(x):
    a, _, b = str(x).partition("/")
    return Fraction(integer(a), integer(b or "1"))


def replay(data):
    values = [
        [Fraction(1)],
        [parse(data.get("constant", 0)), parse(data["variable_scale"])],
    ]

    def linear(row):
        ans = [Fraction(0)] * max(map(len, values))
        for coeff, base in zip(row, values, strict=True):
            f = parse(coeff)
            if f:
                for j, c in enumerate(base):
                    ans[j] += c * f
        while ans and not ans[-1]:
            ans.pop()
        return ans

    assert len(data["gates"]) == 6
    for i, (left, right) in enumerate(data["gates"]):
        a, b = linear(left), linear(right)
        assert len(a) > 1 and len(b) > 1
        result = [Fraction(0)] * (len(a) + len(b) - 1)
        for j, v in enumerate(a):
            for h, w in enumerate(b):
                result[j + h] += v * w
        assert len(result) - 1 == (2, 4, 8, 12, 16, 32)[i]
        values.append(result)
    return linear(data["readout"])


if __name__ == "__main__":
    _, input_name, program_name, bits = argv
    raw = json.loads(Path(input_name).read_text(encoding="utf8"), parse_int=str)
    orig = list(map(parse, raw))
    got = replay(
        json.loads(Path(program_name).read_text(encoding="ascii"), parse_int=str)
    )
    assert len(got) == len(orig) == 33 and orig[32] == got[32] != 0
    error = max(abs(a - b) for a, b in zip(orig, got, strict=True))
    assert error <= Fraction(1, 2 ** int(bits))
    print(
        "Independent replay passed: six products, degree 32, identical leading coefficient, max error <= 2^-"
        + bits
    )
