"""Finite replays for INDEXED-PARITY-CERTIFICATES.md. No PA checker."""
from itertools import product
from random import Random


def spine(z, picks, selected):
    # Independent inside-out truth check for the converse construction.
    index = {t: i for i, t in enumerate(picks, 1) if selected[i-1]}
    parity, negs = 0, []
    for bit in z:
        negs.append(parity != bit)
        parity = bit ^ 1
    for C, *B in product((False, True), repeat=len(picks)+1):
        val = not C if parity else C
        for s in reversed(range(len(z))):
            arg = B[index[s]-1] if s in index else not C
            val = (not val) or arg
            val = not val if negs[s] else ((not C) or val)
        if C and not val:
            return False
    return True


def spines():
    total = 0
    for length in range(1, 5):
        for w in product((0, 1), repeat=length):
            # -1 means no query. Test true and deliberately wrong claims.
            for asked in product((-1, 0, 1), repeat=length):
                picks = [i for i, a in enumerate(asked) if a != -1]
                valid = True
                for b in (0, 1):
                    flags = [asked[i] == b for i in picks]
                    taut = spine([a ^ b for a in w], picks, flags)
                    assert taut == all(w[i] == b for i in picks if asked[i] == b)
                    valid &= taut
                assert valid == all(w[i] == asked[i] for i in picks)
                total += 1
    return total


def division(H, s):
    """All s-digit quotient windows by cycle blocks and full-cycle powers."""
    def edge(i):
        bit, j = divmod(2*i, H)
        return (i, str(bit), j)

    def empty(i):
        return (i, "", i)

    def join(a, b):
        i, x, j = a
        u, y, v = b
        assert j == u
        z = x+y
        assert (i << len(z)) == H*int("0"+z, 2)+v
        return (i, z, v)

    def outer(block):
        left = [empty(block[0][0])]
        right = [empty(block[-1][2])]
        for x in block:
            left.append(join(left[-1], x))
        for x in reversed(block):
            right.append(join(x, right[-1]))
        return left, right[::-1]

    windows = {}
    remaining = set(range(H))
    while remaining:
        origin = min(remaining)
        cycle, j = [], origin
        while j in remaining:
            remaining.remove(j)
            cycle.append(edge(j))
            j = cycle[-1][2]
        assert j == origin
        p = len(cycle)
        if p >= s:
            doubled = cycle+cycle
            blocks = [outer(doubled[k:k+s]) for k in range(0, 2*p, s)]
            for k in range(p):
                b, t = divmod(k, s)
                part = blocks[b][1][t]
                windows[cycle[k][0]] = join(part, blocks[b+1][0][t]) if t else part
        else:
            left, right = outer(cycle)
            powers = [left[p]]
            while 2*len(powers[-1][1]) <= s:
                powers.append(join(powers[-1], powers[-1]))
            copies = {}
            for k in range(p):
                n, tail = divmod(s-(p-k), p)
                if n not in copies:
                    whole = empty(origin)
                    for bit, block in enumerate(powers):
                        if n >> bit & 1:
                            whole = join(whole, block)
                    copies[n] = whole
                windows[cycle[k][0]] = join(join(right[k], copies[n]), left[tail])
            assert len(copies) <= 2
    for i, (start, word, end) in windows.items():
        assert start == i and len(word) == s
        assert divmod(i << s, H) == (int(word, 2), end)
    assert len(windows) == H
    return windows


def subtract_one(word):
    out, a = "", 1
    for bit in reversed(word):
        v = int(bit)-a
        out = str(v % 2)+out
        a = int(v < 0)
    assert int(out, 2)+1 == int(word, 2)+(a << len(word))
    assert not a
    return out


def table():
    rng = Random(33)
    count = borrow = matches = 0
    for H in range(3, 130, 2):
        b = (2*H-1).bit_length()
        B = 1 << b
        for r in [1, b-1, b, b+1, b+2, b+6, b+H, b+3*H+2]:
            c, R = divmod(1 << r, H)
            div = division(H, r-b) if r > b else None
            trans = [[rng.randrange(5) for _ in range(2)] for _ in range(5)]
            sub = [bytes([j]) for j in range(5)]
            if r <= 8:
                for _ in range(2*r):
                    sub = [sub[a]+sub[b2] for a, b2 in trans]
            for i in range(H):
                if div is not None:
                    _, hi, e = div[i]
                    j, low = divmod((B*e-i*R)//H, B)
                    assert j in (-1, 0) and B*e-j*H*B == i*R+H*low
                    if j:
                        hi = subtract_one(hi)
                        borrow += 1
                    word = hi+format(low, f"0{b}b")
                else:
                    word = format(i*c, f"0{r}b")
                assert len(word) == r and int(word, 2) == i*c
                t = i*c*((1 << r)+1)
                assert int(word*2, 2) == t and t.bit_count() % 2 == 0
                if r <= 8:
                    state = 0
                    for bit in word*2:
                        state = trans[state][int(bit)]
                    assert sub[0][t] == state
                    matches += 1
                count += 1
    assert borrow
    return count, borrow, matches


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use enabled assertions")
    print("joint query lists", spines())
    print("addresses, high borrows, direct DFA checks", table())
