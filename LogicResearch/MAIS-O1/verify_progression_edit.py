"""Finite arithmetic and syntax checks for PROGRESSION-EDIT.md."""
from itertools import product
from math import gcd
from random import Random
from verify_quotation_edit import subst, val, wrap, one, two
from verify_operation_links import term

rng = Random(652015)


def word_code(w, a, modulus, start=1):
    for x in w:
        start = (start*a+x) % modulus
    return start


def split(m, a):
    e = m
    while gcd(e, a) > 1:
        e //= gcd(e, a)
    h = 0
    while pow(a, h, m//e):
        h += 1
    return e, h


def period(w, a, e):
    # Track the full affine map, including its translation.
    u = 1 % e
    v = 0
    for j in range(1, e*e+2):
        u = (pow(a, len(w), e)*u) % e
        v = word_code(w, a, e, v)
        if (u, v) == (1 % e, 0):
            return j
    raise AssertionError("permutation did not return")


def pumping():
    trials = nontrivial = 0
    for base, m in product((2, 3, 6, 10, 13, 32, 65), range(1, 60)):
        e, h = split(m, base)
        w = lambda n: tuple(rng.randrange(base) for _ in range(n))
        left, right, leaf = w(3), w(2), w(2)
        u, v = w(5), w(h)
        p = period(left, base, e)
        q = period(right, base, e)
        step = p*q//gcd(p, q)
        orig = word_code(u+leaf+v, base, m)
        for times in (1, 2, 5):
            n = times*step
            assert word_code(u+left*n+leaf+right*n+v, base, m) == orig
            trials += 1
            nontrivial += int(e > 1 and h > 0)
    return trials, nontrivial


def build(bits, add, site=None, shifts=(), tail=one):
    z = tail
    for i in range(len(bits)-1, -1, -1):
        z = ("+", "x", z) if i == site else ("*", two, z)
        if i in shifts:
            assert bits[i] and site is None
            z = ("+", z, ("+", ("S", "x"), "0")) if add else ("+", ("S", "x"), z)
        else:
            z = wrap(bits[i], z, add)
    return z


def edits():
    single = subsets = through = 0
    for add in (False, True):
        for _ in range(160):
            n = rng.randint(5, 35)
            bits = [rng.randrange(2) for _ in range(n)]
            original = val(build(bits, add))
            assert original == (1 << n)+sum(b << i for i, b in enumerate(bits))
            for i in range(5):
                f = build(bits, add, i)
                m = 1 << i
                low, z = original % (2*m), original//(2*m)
                unit = rng.getrandbits(13)
                got = val(subst(f, term(unit)))
                assert got == m*(unit+z)+low
                assert (got-original) % m == 0
                single += 1
            for mask in range(1, 32):
                sites = [i for i in range(5) if mask >> i & 1]
                if not all(bits[i] for i in sites):
                    continue
                m = sum(1 << i for i in sites)
                f = build(bits, add, shifts=sites)
                unit = rng.getrandbits(17)
                assert val(subst(f, term(unit))) == original+m*unit
                subsets += 1
                through += int(len(sites) > 1)
    return single, subsets, through


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("pumping, mixed factors", pumping())
    print("single multipliers, successor sets, repeated sites", edits())
