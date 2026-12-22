"""Independent interpolation check on the pinned degree-32 coefficient and twin data."""

import argparse
from hashlib import sha256
from math import comb
from pathlib import Path
import re

# SHA-256 over LF source bytes at 084c682fdabdd61b3dacb44b6bfecb195a22f322.
ORIGINALS = {
    "Degree32FiveCoefficients": "4482634ff739022d6a968e220126f363a8bbc990dd2e2645561c29da07a56bbc",
    "MultiplicationFieldExchange": "e516ed93ffe748f9f02e0d8d543e940ce366d939233549b666415bd434444be0",
    "Product24TwinBridge": "bb520ff21624c577280d13b5523d72cbe1945c8b55bb6325aee4452763999359",
    "Product24TwinConjugate": "b43a4f4ffec17c42f462d6610728a72536159f7c144545abeefdb03706ebcbb2",
    "Product24TwinModel": "d5336df4aee1d477c218938fa83f84a7cff9f9b769a854fe46fec4c03e3a811c",
    "Product24TwinNeighborhood": "87ebe0b60054e295d3957f51384d0e61b2166c4700ff8752219ca95b7ec106db",
    "Product24TwinOpen": "e3b216cea43ca2fb864c18cd4c4388bd57842d554673dcd3869877855afd2277",
    "Product24TwinScale": "5f94c66a3a2f7c722c1f8d30c823b5853ce4d31b5d462df65e63b199bef61ddf",
    "Product24TwinSplit": "ca9d5b7a351bccfc2472ca5bbc39b2d332e9e0cfc11f731e0825e8f3f4ee1ff2",
    "Product24Twins": "080ec9e70d73aae917e32d1e74d6bcc98b5c02753096c5845551c07d68f2200d",
}


def load(folder, name):
    data = (folder / "MatrixCertificates" / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == ORIGINALS[name], name
    return data.decode()


def vector(text, key, size):
    body, = re.findall(r"(?m)^.*?\bdef " + key + r"\s*:[^\n]*?!\[([^]]+)\]", text)
    row = [int(x.strip()) for x in body.split(",")]
    assert len(row) == size
    return row


def five_rows():
    """Columns of 1,i,j,k,m,n in D*(C*(D+i*C+j*X^4+k)+m*X^4+n)."""
    def mul(f, g):
        return [sum(f.get(i, 0)*g.get(k-i, 0) for i in f) for k in range(33)]

    c = {8: 1, 3: 1}
    d = {12: 1, 8: 1, 7: 1, 3: 1}
    cols = [mul(d, dict(enumerate(mul(c, f)))) for f in (d, c, {4: 1}, {0: 1})]
    cols += [mul(d, f) for f in ({4: 1}, {0: 1})]
    rows = list(zip(*cols))
    assert rows[32] == (1, 0, 0, 0, 0, 0) and rows[31] == (0,)*6
    assert [rows[i] for i in (23, 24, 15, 16, 7)] == [
        (6, 3, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0), (0, 0, 2, 2, 0, 0),
        (0, 0, 0, 1, 1, 0), (0, 0, 0, 0, 1, 1)]
    print("product20", "linear determinant", 3*1*2*1*1)


def scaled(twist, w, x):
    a = 256*x**2
    b = (16*a+w[0]*x)*(16*a+w[1]*x)
    c = (16*b+w[2]*x+w[3]*a)*(16*b+w[4]*x+w[5]*a)
    d = (16*b+w[6]*x+w[7]*a)*(16*c+w[8]*x+w[9]*a+w[10]*b)
    u, v = (sum(w[k+j]*f for j, f in enumerate((x, a, b, c))) for k in (11, 15))
    e = (16*d+u)**2 + v**2 if twist else (16*d+u)*(16*d+v)
    f = (16*c+w[19]*x+w[20]*a+w[21]*b)*(16*e+w[22]*x+w[23]*a+w[24]*b+w[25]*c+w[26]*d)
    return w[27] + 256*sum(w[28+j]*z for j, z in enumerate((x, a, b, c, d, e, f)))


def target(x):
    octic = x**8-6*x**6+10*x**4+12*x**3+36*x**2
    twelfth = x**12-4*x**10+2*x**9-3*x**8-x**5-2*x**4-2*x**3+x**2+x-2
    quartic = x**4-2*x**2+6*x
    return octic*(twelfth**2-quartic**2+2*x**4+x**2-3*x)-2*twelfth+2*octic-3*x**4+x**2+3*x-2


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) % 101 for col in zip(*b)] for row in a]


def det(a):
    u = [row[:] for row in a]
    d = 1
    for i in range(33):
        t = next(j for j in range(i, 33) if u[j][i])
        if i != t:
            u[i], u[t] = u[t], u[i]
            d = -d
        d = d*u[i][i] % 101
        s = pow(u[i][i], -1, 101)
        for j in range(i+1, 33):
            r = u[j][i]*s
            u[j] = [(x-r*y) % 101 for x, y in zip(u[j], u[i])]
    return d


def twins(src):
    live = [0, None, 1, 3] + list(range(2, 33))
    nodes = [i*58 % 101 for i in range(33)]
    # Coefficient of e in the Lagrange interpolant at 0,1,...,32 mod 101.
    # Each raw weight is affine in e. Bounds on e-degrees of a,b,c,d,e_gate,f
    # and the final readout are respectively 0,2,4,6,12,16,17.
    weights = [-sum(pow(i, -1, 101) for i in range(1, 33)) % 101]
    weights += [(-1)**(i-1)*comb(32, i)*pow(i, -1, 101) % 101 for i in range(1, 33)]
    assert len(set(nodes)) == 33
    assert [sum((e**k)*v for e, v in enumerate(weights)) % 101 for k in range(33)] == [0, 1]+[0]*31
    for twist in (False, True):
        w = vector(src["Product24TwinModel"], "twistOrigin" if twist else "splitOrigin", 35)
        assert (w[15] != 0 if twist else w[11] != w[15])
        assert all(scaled(twist, w, x) == 16*target(256*x) for x in range(-16, 17))
        data = src["Product24TwinConjugate" if twist else "Product24TwinSplit"]
        a, b = ([vector(data, letter+str(i), 33) for i in range(33)] for letter in "ab")
        deriv = []
        for j in range(33):
            series = [[(v+e*(l == j)) % 101 for v, l in zip(w, live)] for e in range(33)]
            deriv.append([sum(scaled(twist, ww, x)*v for ww, v in zip(series, weights)) % 101 for x in nodes])
        assert a == [list(v) for v in zip(*deriv)]
        assert matmul(a, b) == matmul(b, a) == [[int(i == j) for i in range(33)] for j in range(33)]
        determinants = det(a), det(b)
        assert determinants == ((1, 1) if twist else (97, 25))
        print("twist", twist, "common target, derivatives, both inverse products OK, determinants", determinants)


def main():
    if not __debug__:
        raise RuntimeError("Recompute without -O to enable arithmetic checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("originals", type=Path, help="MatrixFormal at 084c682f")
    folder = parser.parse_args().originals
    src = {name: load(folder, name) for name in ORIGINALS}
    five_rows()
    twins(src)


if __name__ == "__main__":
    main()
