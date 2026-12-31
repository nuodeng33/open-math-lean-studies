"""Integer Chern computations only. No assertion about periods or monodromy."""


class R:
    """A^*(S)[k,u,v]/(k^3,u^3,v^2-uv+u^2), H,c,b from base."""

    def __init__(self, data=0):
        self.d = {}
        if isinstance(data, int):
            if data:
                self.d[(0,) * 6] = data
        else:
            for key, val in data.items():
                self._put(key, val)

    def _put(self, key, val):
        H, c, b, k, u, v = key
        if H + c + 2 * b > 2 or k > 2 or u > 2:
            return
        if v >= 2:
            self._put((H, c, b, k, u + 1, v - 1), val)
            self._put((H, c, b, k, u + 2, v - 2), -val)
            return
        self.d[key] = self.d.get(key, 0) + val
        if self.d[key] == 0:
            del self.d[key]

    def __add__(self, other):
        if isinstance(other, int):
            other = R(other)
        out = R(self.d)
        for key, val in other.d.items():
            out._put(key, val)
        return out

    __radd__ = __add__

    def __neg__(self):
        return R({k: -v for k, v in self.d.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            other = R(other)
        out = R()
        for k1, v1 in self.d.items():
            for k2, v2 in other.d.items():
                out._put(tuple(a + b for a, b in zip(k1, k2)), v1 * v2)
        return out

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        r = R(1)
        for _ in range(n):
            r *= self
        return r

    def __eq__(self, other):
        if isinstance(other, int):
            other = R(other)
        return self.d == other.d

    def coeff(self, i, n):
        return R({k[:i] + (0,) + k[i + 1:]: a for k, a in self.d.items() if k[i] == n})

    def __repr__(self):
        terms = []
        for key, val in sorted(self.d.items(), reverse=True):
            s = ''.join(f'{x}^{a}' if a > 1 else x for x, a in zip('Hcbkuv', key) if a)
            terms.append(f'{val:+d}{s}')
        return ''.join(terms).lstrip('+') or '0'


H, c, b, k, u, v = (R({tuple(int(i == j) for i in range(6)): 1}) for j in range(6))
w = u - v
assert v * w == u**2
E = [R(1)]
for r in (H + 3*v, H + 2*v + w, H + v + 2*w, H + 3*w):
    E = [E[0]] + [E[i] + E[i-1] * r for i in range(1, len(E))] + [E[-1]*r]
print('Chern E', E)
assert E[4] == 21*H**2*u**2
D = H+3*k
K3 = E[3]-D*E[2]+D**2*E[1]-D**3
line_sum = ((k+u)*K3).coeff(4, 2)
print('trace', line_sum)
assert line_sum == 6*H**2+3*H*k-9*k**2
P = H**2-3*H*k+9*k**2
assert D*P == 0
assert 3*line_sum-21*H**2 == (-3)*P
c1, c2, c3 = c+3*k, b+3*c*k+3*k**2, 3*b*k+3*c*k**2
chi = (D*(c3-D*c2+D**2*c1-D**3)).coeff(3, 2)
print('Euler', chi)
assert chi == 12*c*H-30*H**2
for d in range(1,5):
    a = 9*d*d
    N = 21*a
    dimV = 6 - 108*d + 30*a
    print(f'P^2: d={d} one family N={N} v={dimV} loops={(N+dimV-1)//dimV}')
assert (377+168-1)//168 == 3
print('checks passed')
