"""The determinant inequality in note 92, using integer coefficients."""
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run without -O.")


class Poly(dict):
    def __init__(self, data):
        if isinstance(data, int):
            data = {(0, 0): data}
        super().__init__({k: v for k, v in data.items() if v})

    def __add__(a, b):
        c = defaultdict(int, a)
        for i, v in Poly(b).items():
            c[i] += v
        return Poly(c)

    __radd__ = __add__

    def __neg__(a):
        return Poly({k: -v for k, v in a.items()})

    def __sub__(a, b):
        return a + -Poly(b)

    def __rsub__(a, b):
        return Poly(b) + -a

    def __mul__(a, b):
        c = defaultdict(int)
        b = Poly(b)
        for (i, j), v in a.items():
            for (k, l), w in b.items():
                c[i+k, j+l] += v*w
        return Poly(c)

    __rmul__ = __mul__

    def __pow__(a, k):
        v = Poly(1)
        for _ in range(k):
            v = v*a
        return v


def check():
    x, y = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    R = 8 + 24*(x*x + y*y) + 4*(x**4 + y**4)
    a = (x+y)*(16 + 9*x*x + 9*y*y - 2*x*y)
    b = (x-y)*(16 + 9*x*x + 9*y*y + 2*x*y)
    c = 2*(x*x-y*y)*(2*x*x + 2*y*y + 5)
    assert R-a-b+c == 2*(x-1)*(4*x**3-5*x*x+12*x-4-7*y*y)
    assert R-a+b-c == 2*(1-y)*(4+7*x*x-12*y+5*y*y-4*y**3)
    assert R+a-b-c == 2*(1+y)*(4+7*x*x+12*y+5*y*y+4*y**3)
    S = a**2 + b**2 + c**2
    T = a**4 + b**4 + c**4
    det = 27*R**4 - 39*S*R**2 + 124*a*b*c*R + 12*(2*T-S**2)
    assert not any((k | l) % 2 for k, l in det)
    D = max(j for i, j in det)//2
    s = sum((1+x)**(i//2)*(1+y)**(D-j//2)*v for (i, j), v in det.items())
    assert D == 7 and len(s) == 61 and min(s.values()) == 24288
    assert all(s[k] > 0 for k in [(2, 0), (0, 2), (0, 7)])
    print("92 PASS. The three sign identities and 61 positive determinant coefficients.")


if __name__ == "__main__":
    check()
