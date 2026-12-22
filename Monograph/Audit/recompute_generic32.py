"""Independent rational and integer checks on the original degree-32 data."""

from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path
import argparse
import re

ORIGINALS = {
    "Degree32BBranchArithmetic": "fdeafb076ace3a48d0e02fa0bb42cd8a4746934911db579ad8abbf15cc8531e4",
    "Degree32TwoBranches": "ee0d3f9b1b901cdfdbf67098fdfdca27a790e5d02afe8371db445dc102c7bf4d",
    "FivefoldBallWitness": "5746544bbceaa77daaaff3423e9d3581cad300edd88e9b63e066560cdcfeaa3b",
}


def load(folder, name):
    data = (folder / "MatrixCertificates" / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == ORIGINALS[name]
    return data.decode()


def vector(text, key, n, cast=int):
    body, = re.findall(r"(?m)^.*?\bdef " + key + r"\s*:[^\n]*?!\[([^]]+)\]", text)
    row = [cast(x.strip()) for x in body.split(",")]
    assert len(row) == n
    return row


def interpolate(values):
    """Recover ascending coefficients from values at 0 through n by forward differences."""
    result = [Q(0)] * len(values)
    layer = [Q(x) for x in values]
    falling = [Q(1)]
    for k in range(len(values)):
        for j, c in enumerate(falling):
            result[j] += layer[0] * c / factorial(k)
        layer = [b - a for a, b in zip(layer, layer[1:])]
        falling = [a - k*b for a, b in zip([0]+falling, falling+[0])]
    return result


def det_integer(matrix):
    """Fraction-free elimination, including sign for row interchanges."""
    a = [list(row) for row in matrix]
    denom = sign = 1
    for k in range(len(a)-1):
        pivot = next(i for i in range(k, len(a)) if a[i][k])
        if pivot != k:
            sign = -sign
            a[k], a[pivot] = a[pivot], a[k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j], rem = divmod(a[i][j]*a[k][k] - a[i][k]*a[k][j], denom)
                assert not rem
        denom = a[k][k]
    return sign * a[-1][-1]


def model(z, x):
    c = x**8 + z[0]*x**6 + z[1]*x**5 + z[2]*x**3
    c += sum(z[j]*x**u for j, u in enumerate([0, 1, 2, 4], start=5))
    d = x**12 + (z[0]+z[3])*x**10 + (z[1]+z[4])*x**9 + z[9]*x**8
    d += (z[2] + z[0]*z[4] + z[1]*z[3])*x**7
    d += sum(z[j]*x**(16-j) for j in range(10, 17))
    low = [x**4, x**2, x, 1]
    basis = [d*c*c] + [d*c*u for u in low] + [d*u for u in low] + [c] + low
    return c*d*d + sum(w*h for w, h in zip(z[17:], basis, strict=True))


def slope(z, j, x):
    # The degree in each coordinate is at most three, so this stencil is exact.
    def at(h):
        w = z.copy()
        w[j] += h
        return model(w, x)
    a, rem = divmod(at(-2) - 8*at(-1) + 8*at(1) - at(2), 12)
    assert rem == 0
    return a


def branches(folder):
    raw = load(folder, "Degree32BBranchArithmetic")
    statement = load(folder, "Degree32TwoBranches")
    target = [0]*33
    body = statement.split("def integerTarget", 1)[1].split("theorem common_target", 1)[0]
    for c, k in re.findall(r"C \((-?\d+) : ℝ\)\*X\^(\d+)", body):
        target[int(k)] += int(c)
    assert target[-2:] == [0, 1]
    for side in range(2):
        z = vector(raw, f"pt{side}", 31)
        assert z[9] == side
        u, v, w, s, t = z[:5]
        delta = w - u*t - v*s + 2*s*t
        assert delta == 6
        assert interpolate([model(z, x) for x in range(33)]) == target
        jac = [[slope(z, j, x) for j in range(31)] for x in range(31)]
        det = det_integer(jac)
        coeff_det, rem = divmod(det, prod(factorial(i) for i in range(31)))
        assert not rem and coeff_det and det % 101
        section = raw.split(f"namespace B{side}", 1)[1].split(f"end B{side}", 1)[0]
        a = [vector(section, f"A{i}", 31) for i in range(31)]
        inv = [vector(section, f"I{i}", 31) for i in range(31)]
        assert a == [[j % 101 for j in row] for row in jac]
        for i, row in enumerate(a):
            for j, col in enumerate(zip(*inv)):
                assert sum(x*y for x, y in zip(row, col)) % 101 == (i == j)
        print("B", side, "d8", z[9], "delta", delta, "det(coeff)", coeff_det, "det(sample)%101", det % 101)


def program(z, shape, x):
    regs = [1, x, x*x]
    offset = 0
    for i, j in [(2, 2), (3, 3), (3, 4), shape, (14-sum(shape), 6)]:
        def factor(h):
            nonlocal offset
            row = regs[h] + sum(z[offset+r-1]*regs[r] for r in range(1, h))
            offset += h-1
            return row
        regs.append(factor(i) * factor(j))
    assert offset == 27
    return regs, sum(w*v for w, v in zip(z[offset:], regs, strict=True))


def normalize(z, shape):
    """Change basis in both rows of each gate and in the final readout."""
    g, beta = z[0]+z[1], z[0]*z[1]
    a, b, e, d = z[2], z[3]+beta, z[4], z[5]+beta
    B = (b+d+1)/Q(2)
    D = B-1
    E = (a*d+b*e) - (a+e)*D - g*(b*d-B*D)
    A = a+e-E
    m, n = b*d-B*D, a*e-A*E
    out = [g, 0, A, B, E, D]
    for h in [3, 4, *shape, 14-sum(shape), 6, 8]:
        slot = 0 if h == 8 else 1
        row = [0]*slot + z[len(out):len(out)+h-slot] + [1] + [0]*8
        row[2] += beta*row[3] + n*row[4]
        row[3] += m*row[4]
        out += row[slot:h]
    assert len(out) == 35 and out[1] == 0 and out[3] == out[5]+1
    return out


def check_wire(z, shape):
    w = normalize(z, shape)
    values = []
    for x in range(33):
        old, y = program(z, shape, x)
        new, u = program(w, shape, x)
        assert old[5:] == new[5:] and y == u
        values.append(y)
    output = interpolate(values)
    assert output[32] == z[34] and output[31] == z[34]*8*(z[0]+z[1])
    return w, output


def witness(folder):
    z = vector(load(folder, "FivefoldBallWitness"), "weights", 35, Q)
    w, y = check_wire(z, (3, 5))
    assert not any(y[:5]) and y[32] == 1
    v = Q(131, 256)
    center = [0]*5 + [sum(comb(n, j)*v**(n-j) for n in (31, 32) if n >= j) for j in range(5, 33)]
    errors = [abs(x-y) for x, y in zip(y, center)]
    assert max(errors) < Q(1, 2**97)
    square = sum(e*e for e in errors)
    assert square < Q(1, 2**160)
    trimmed = w.copy()
    trimmed[27:32] = [0]*5
    step = [program(trimmed, (3, 5), x) for x in range(33)]
    octic = interpolate([r[4] for r, _ in step[:9]])
    low = interpolate([b for _, b in step])
    k = octic[3] - w[0]*octic[4]
    assert k == w[2]*w[5]+w[3]*w[4]-w[0]*(w[3]*w[5]+w[0]*(w[2]+w[4])) < -9
    nums = [k*low[j] + (w[0]*low[4]-low[3])*(octic[j] if j <= 8 else 0) for j in range(5, 33)]
    assert nums == [k*q for q in y[5:]]
    gap = sum((n-k*c)**2 for n,c in zip(nums, center[5:])) - Q(1, 2**160)*k**2
    assert gap == k*k*(square-Q(1, 2**160)) < 0
    print("square16 witness", "K<-9", "gap<0", "max row", errors.index(max(errors)),
          "max error < 2^-97", "squared distance < 2^-160")


def main():
    if not __debug__:
        raise RuntimeError("Recompute without -O to enable arithmetic checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("originals", type=Path, help="MatrixFormal at 084c682f")
    folder = parser.parse_args().originals
    branches(folder)
    witness(folder)
    for shape in [(3,5), (4,5), (5,5)]:
        for h in range(12):
            z = [Q(((j+2)*(h+1)**2 + j*j*7 + 3*h) % 13 - 6, 3+(h % 2)) for j in range(35)]
            z[34] = (0, -1, 2)[h % 3]
            if h < 6:
                z[1] = z[0]
                z[4:6] = z[2:4]
            check_wire(z, shape)
    print("three shapes, 36 extra exact normalization checks")


if __name__ == "__main__":
    main()
