"""Finite checks for TIGHT-JOINT-CUT-OBSTRUCTION.md, without PA proofs."""
from itertools import product
from fractions import Fraction


def thue(s):
    return s.bit_count() & 1


def phase_data(r):
    H = 2*r+1
    k0 = (4*r*H-1).bit_length()
    D = 1 << k0
    c = (1 << r)//H
    return H, k0, D, c, c*((1 << r)+1)


def synchronization():
    checks = 0
    for k in range(1, 9):
        n = 5 << (k-1)
        residues = {}
        for a in range(1600):
            word = bytes(thue(a+j) for j in range(n))
            residue = a % (1 << k)
            assert residues.setdefault(word, residue) == residue
            checks += 1
    return checks


def phase_separation():
    checks = 0
    for r in list(range(16, 80))+[96, 128, 192, 256, 320]:
        H, k0, D, c, P = phase_data(r)
        assert r > k0 and r*P < 1 << (2*r)
        for i in range(1, r+1):
            assert i*c < 1 << r and thue(i*P) == 0
            for k in range(k0, 2*r+1):
                s = 1 << k
                residue = i*P % s
                assert 2*H*D*min(residue, s-residue) >= s
                checks += 1
        # The logarithmic potential adds for every split by exact cross products.
        for n in [P-1, r*P]:
            for cut in (1, n//4, n//2, n-1):
                d = 5*D
                whole = 1+Fraction(n, d)
                left = 1+Fraction(cut, d+n-cut)
                right = 1+Fraction(n-cut, d)
                assert whole == left*right
    return checks


def gap_table(word, marks):
    """Keep unmarked prefix and suffix data at each shared binary grammar rule."""
    seen, gaps = {}, set()

    def visit(a, b):
        key = word[a:b], marks[a:b]
        if key in seen:
            return seen[key]
        if a+1 == b:
            result = (b"" if marks[a] else word[a:b],)*2 + (not marks[a],)
        else:
            j = (a+b)//2
            u, v, empty_left = visit(a, j)
            x, y, empty_right = visit(j, b)
            gaps.add(v+x)
            result = (u+x if empty_left else u, v+y if empty_right else y,
                      empty_left and empty_right)
        seen[key] = result
        return result

    visit(0, len(word))
    return gaps


def spine(r):
    _, _, _, _, P = phase_data(r)
    word = bytes(thue(s) for s in range(r*P+1))
    deferred = [s//P if s % P == 0 else 0 for s in range(len(word))]
    negation = [int(s > 0 and word[s] == word[s-1]) for s in range(len(word))]
    seen, parity, marks = set(), 0, []
    for bit, toggle, label in zip(word, negation, deferred, strict=True):
        parity ^= toggle
        assert parity == bit
        marks.append(int(label not in seen))
        seen.add(label)
        parity ^= 1
    assert parity == 1
    assert [i for i, x in enumerate(marks) if x] == list(range(0, len(word), P))
    for extra in (False, True):
        new_marks = bytes(int(x or (extra and i % P == P//2))
                          for i, x in enumerate(marks))
        gaps = gap_table(word, new_marks)
        for j in range(r):
            start, stop = j*P+1, (j+1)*P
            cursor, parts = start, []
            for s in range(start, stop+1):
                if new_marks[s]:
                    piece = word[cursor:s]
                    assert piece in gaps
                    parts.append(piece)
                    if s < stop:
                        parts.append(word[s:s+1])
                    cursor = s+1
            assert b"".join(parts) == word[start:stop]
    # Direct inside-out evaluation of C -> (the spine centered at not C).
    count = 0
    for C, *B in product((False, True), repeat=r+2):
        value = not C
        for op, label in zip(reversed(negation), reversed(deferred), strict=True):
            value = (not value) or B[label]
            value = (not value) if op else ((not C) or value)
        assert (not C) or value
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("factor starts", synchronization())
    print("phase comparisons", phase_separation())
    print("spine assignments", sum(spine(r) for r in range(4, 9)))
