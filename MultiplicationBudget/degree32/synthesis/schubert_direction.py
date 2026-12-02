"""Verify universal characteristic-two coefficient identities, not point counts.

Use any Python 3.9+ interpreter. Terms are tuples of variable names and
coefficients are in F_2. The support is small enough to use naive products.
"""
from itertools import permutations


class Poly(frozenset):
    def __add__(self, other):
        return Poly(self.symmetric_difference(other))

    def __mul__(self, other):
        terms = set()
        for left in self:
            for right in other:
                term = tuple(sorted(left + right))
                terms.symmetric_difference_update([term])
        return Poly(terms)

    def sq(self):
        return Poly(tuple(sorted(m + m)) for m in self)

    def at_zero(self, *names):
        return Poly(m for m in self if all(n not in m for n in names))


zero, one = Poly(), Poly([()])


def var(name):
    return Poly([(name,)])


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), zero)


def main():
    # p_j denotes the coefficient at deficit j, with p_0=1 and p_1=0.
    p = [one, zero] + [var(f"p{i}") for i in range(2, 18)]
    s, t, r, m, n, h, z, u, v, d0 = map(var, "strmnhzuvj")
    d7 = p[5] + p[3] * s + p[2] * t
    D = [one, zero, s, t, r, d7, m, n, h, z, u, v, d0]
    # E = reverse(target) / reverse(D)^2 to order 17.
    E = []
    for j in range(18):
        E.append(p[j] + sum((D[i].sq() * E[j - 2*i]
                             for i in range(1, j//2 + 1)), zero))
    # B_j is reverse(D) times the high-deficit tail of E.
    B = {20-j: sum((D[i] * E[j-i] for i in range(j-8)), zero)
         for j in range(9, 18)}
    b = {i: B[i] for i in (11,10,9,7)}
    for i in (6,5,3):
        b[i] = B[i] + E[8-i] * B[8]
    for entry in b.values():
        assert entry == entry.at_zero("z","u","v","j")

    q2, q3, q4, q5, q6, q7 = p[2:8]
    q9, q10, q11 = p[9:12]
    q13 = p[13]
    M = [
        [q9, q5, q3, zero],
        [q10 + q5.sq(), q6 + q3.sq(), q4 + q2.sq(), q2],
        [q11, q7, q5, q3],
        [q13 + q3*q5.sq(), q9 + q3*q3.sq(), q7 + q3*q2.sq(), q5],
    ]
    k = s.sq() + r
    transformed = [one, s.sq(), t.sq(), k.sq()]
    assert [dot(row, transformed) for row in M] == [E[i] for i in (9,10,11,13)]
    assert b[11] == E[9] and b[10] == E[10]
    assert b[9] == E[11] + s*E[9]
    assert b[7] == E[13] + s*b[9] + t*b[10] + k*b[11]
    assert b[6] + b[6].at_zero("m","n","h") == s*m.sq() + n.sq()
    assert b[5] + b[5].at_zero("m","n","h") == t*m.sq() + b[11]*m
    assert b[3] + b[3].at_zero("h") == b[11]*h

    # Universal eta-slope and z-slope after clearing the unit b_11.
    C = E[:9][::-1]
    dstar = [x.at_zero("u","v","j","z") for x in reversed(D)]
    def convolution(x, y):
        out = [zero] * (len(x)+len(y)-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                out[i+j] = out[i+j] + a*b
        return out
    rem = convolution(C,C)
    quotient = [zero]*5
    for i in reversed(range(5)):
        quotient[i] = rem[i+12]
        for j, a in enumerate(dstar):
            rem[i+j] = rem[i+j] + a*quotient[i]
    delta = rem[11]
    assert quotient[1] == t and quotient[2] == s
    ell_rem = rem[7] + q3*rem[10] + q2*rem[9]
    ell_b = b[7] + q3*b[10] + q2*b[9]
    z_num = b[11]*ell_rem + delta*ell_b
    assert z_num + z_num.at_zero("p13") == delta*q13
    g = convolution(C,[zero, t+q3, s+q2, zero, one])
    g = [a+c for a,c in zip(g,dstar)]
    def pi_g(i):
        return g[i] + C[i]*g[8]
    eta_num = b[11]*(pi_g(3)+t*pi_g(6)+s*pi_g(5)+b[11]) + z_num
    assert eta_num + eta_num.at_zero("n") == b[11]*q2*n
    assert eta_num + eta_num.at_zero("m") == b[11]*q3*m

    # Finite high coordinates, b11=0: the full intercept for three low
    # coefficients.  Here the independent abstract B_* suffices.
    Z = [zero,v,u,z]
    new_d = [a+(Z[i] if i<len(Z) else zero) for i,a in enumerate(dstar)]
    qadd = convolution(Z,[var(f"bt{i}") for i in range(12)])
    square_part = convolution(convolution(Z,Z),C)
    rem = [a+b for a,b in zip(qadd,square_part)]
    for i in reversed(range(3)):
        coefficient = rem[12+i]
        for j, val in enumerate(new_d):
            rem[i+j] = rem[i+j]+coefficient*val
    def low_degree(term):
        return sum(name in {"u","v","z"} for name in term)
    assert all(low_degree(term)<=3 for f in rem for term in f)
    assert all(low_degree(term)<=2 for i in range(6,12) for term in rem[i])
    fifth = rem[5]+q3*rem[8]
    assert Poly(term for term in fifth if low_degree(term)==3) == z*z.sq()

    def specialize(f):
        nonzero = {"p2","p3","p9"}
        return sum(all(a in nonzero for a in term) for term in f) % 2

    mat = [[specialize(a) for a in row] for row in M]
    determinant_mod_two = sum(all(mat[i][j] for i,j in enumerate(perm))
                              for perm in permutations(range(4))) % 2
    assert determinant_mod_two == 1
    print("F_2 symbolic identities at deficits 9..17 passed.")
    print("M at p2=p3=p9=1, all other free coefficients zero:", mat)
    print("det M = 1 at this specialization.")


if __name__ == "__main__":
    main()
