"""Test the binary leading resultant for fixed sextic shapes, over F_101.

With s=1, the divisor is D(x-a). The two coefficients of the remainder of
x^32 at powers 5 and 3 have bounded degrees 27 and 29 in a. The target
is centered. With s=0 and a=1, the first remainder coefficient is C(32,5).
This supplies small, reproducible nonvanishing witnesses, without root counts
in a finite field being used to infer characteristic-zero counts.
"""

from math import comb

P = 101


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    out = p[:] + [0] * max(0, len(q) - len(p))
    for i, c in enumerate(q):
        out[i] = (out[i] + c) % P
    return trim(out)


def scale(p, c):
    return trim([c * e % P for e in p])


def mul(p, q):
    out = []
    for k, c in enumerate(q):
        out = add(out, [0] * k + scale(p, c))
    return out


def product(factors):
    out = [1]
    for f in factors:
        out = mul(out, f)
    return out


def divrem(p, q):
    assert q
    r = p[:]
    while r and len(r) >= len(q):
        k = len(r) - len(q)
        r = add(r, [0] * k + scale(q, -r[-1] * pow(q[-1], -1, P)))
    return r


def gcd(p, q):
    while q:
        p, q = q, divrem(p, q)
    return scale(p, pow(p[-1], -1, P)) if p else []


def interpolate(values):
    # Newton forward interpolation on 0,1,...,len(values)-1.
    differences = values[:]
    out, basis = [], [1]
    for i in range(len(values)):
        out = add(out, scale(basis, differences[0]))
        differences = [(y - x) % P for x, y in zip(differences, differences[1:])]
        basis = scale(mul(basis, [-i, 1]), pow(i + 1, -1, P))
    return out


def read(p, i):
    return p[i] if len(p) > i else 0


def shape_test(d):
    assert len(d) == 7 and d[-1] == 1
    samples = []
    for a in range(31):
        coeffs = [sum(comb(j, k) * d[j] * (-a)**(j-k) for j in range(k,7)) % P
                  for k in range(7)]
        rem = divrem([0] * 32 + [1], coeffs)
        samples.append((read(rem, 5), read(rem, 3)))
    f, h = [interpolate(list(col)) for col in zip(*samples)]
    assert len(f) <= 28 and len(h) <= 30 and comb(32,5) % P
    return len(f)-1, len(h)-1, gcd(f,h)


def phi7_boundary():
    d = [1]*7
    rem = lambda n: divrem([0]*n+[1], d)
    linear = (32*read(rem(31),5), 32*read(rem(31),3)-4*read(rem(32),4))
    assert linear == (0,28)
    vals = [(read(rem(32-j),5),read(rem(32-j),3)) for j in (0,2,3,4,5)]
    assert vals == [(0,0)]*4 + [(100,100)]
    print('Phi_7 boundary: u slopes', linear, 'first pure powers at z^5')


def main():
    lin = lambda v: [-v, 1]
    quad = lambda v: [1+v*v, -2*v, 1]
    shapes = {
        "0 real": product([quad(0),quad(1),quad(3)]),
        "2 real": product([lin(0),lin(3),quad(0),quad(1)]),
        "4 real": product([lin(0),lin(1),lin(2),lin(4),quad(0)]),
        "6 real": product([lin(j) for j in (0,1,-1,2,-2,5)]),
        "central symmetry": product([lin(j) for j in (-3,-2,-1,1,2,3)]),
        "Phi_7 boundary": [1]*7,
    }
    for desc, shape in shapes.items():
        dega, degb, common = shape_test(shape)
        print(desc, 'degrees', dega, degb, 'monic gcd', common)
        if desc.startswith(('central','Phi_7')):
            assert len(common)>1
        else:
            assert common==[1]
    phi7_boundary()


if __name__ == '__main__':
    main()
