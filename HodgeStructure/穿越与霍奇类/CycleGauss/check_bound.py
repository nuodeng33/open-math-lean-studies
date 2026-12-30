"""Independent exact ideal membership in Z_3[i][y]/(3^15,y^60)."""

from math import comb, gcd, isqrt


def mul(a, b, cap):
    ans = [0] * (2*cap)
    for i in range(cap):
        u, v = a[2*i:2*i+2]
        if not (u or v):
            continue
        for j in range(cap-i):
            x, y = b[2*j:2*j+2]
            ans[2*(i+j)] += u*x - v*y
            ans[2*(i+j)+1] += v*x + u*y
    return ans


def real(row, cap):
    a = [0] * (2*cap)
    for i,x in enumerate(row[:cap]):
        a[2*i] = x
    return a


def rows(k, cap, imaginary):
    H = real([comb(6,j) + (comb(3,j) if j <= 3 else 0) + int(j == 0)
              for j in range(7)], cap)
    assert H[:13:2] == [3, 9, 18, 21, 15, 6, 1]
    f = mul(H,H,cap)
    f[22] += 1
    f[23] += imaginary
    g = [0,0] + H[:-2]
    for j in range(k+1):
        p = real([1], cap)
        for t in range(k):
            p = mul(p, g if t < j else f, cap)
        for shift in range(cap):
            if not any(p):
                break
            yield p
            yield [(-p[i+1] if i % 2 == 0 else p[i-1]) for i in range(len(p))]
            p = [0,0] + p[:-2]


def test(k, imaginary, targets):
    cap = 12*k
    mod = 3**(3*k)
    data = [[v % mod for v in r] for r in rows(k, cap, imaginary)]
    target = [[v % mod for v in real(row,cap)] for row in targets]
    # Column order is fixed. At each column pick a generator of the image,
    # retain its annihilator multiple and continue on the exact kernel.
    length = 0
    active = [True] * len(target)
    for col in range(2*cap):
        j = min(range(len(data)), key=lambda i:gcd(data[i][col],mod), default=None)
        val = mod if j is None else gcd(data[j][col],mod)
        z = val
        while z > 1:
            z //= 3
            length += 1
        if val < mod:
            pivot = data.pop(j)
            inv = pow(pivot[col] // val,-1,mod)
            pivot = [x*inv % mod for x in pivot]
            assert pivot[col] == val
            for r in data:
                if not r[col]:
                    continue
                c = r[col] // val
                r[col:] = [(x-c*y) % mod for x,y in zip(r[col:],pivot[col:])]
            extra = [(mod // val)*x % mod for x in pivot]
            if any(extra):
                data.append(extra)
        for i,r in enumerate(target):
            if not active[i]:
                continue
            if r[col] % val:
                active[i] = False
            elif r[col]:
                c = r[col] // val
                r[col:] = [(x-c*y) % mod for x,y in zip(r[col:],pivot[col:])]
    return length, active


def delta(b):
    return [0] + [comb(3**b,j) for j in range(1,60)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    l = 1102249
    assert l-1 == 2*28*(3**9) and all(l % t for t in range(2,isqrt(l)+1))
    print("Cover prime", l, "verified by trial division.")
    for c in (0,1):
        a = test(1,c, [[9],[27]])
        b = test(5,c, [delta(8),delta(9),delta(10)])
        print("c = 1 +", c, "i:", a, b)
        assert a == (26,[False,True])
        assert b == (390,[False,bool(c),True])
