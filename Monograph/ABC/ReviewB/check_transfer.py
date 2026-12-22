"""Verify reductions from the full eleven ordered equations to finite-field charts.

Use Python 3.10+ and python-flint. The argument is the parent of the five
unmodified directories emitted by the frozen S generators. No generator
module is imported here. Preconditioned steps are tested on rational
polynomials before reduction to avoid dropping lower p-divisible terms.
"""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re
from flint import fmpq, fmpq_mpoly_ctx, nmod_poly, fmpq_poly


def require(test, message):
    if not test:
        raise ValueError(message)


def ctx(names):
    return fmpq_mpoly_ctx.get(tuple(names))


def long_division(f, g):
    """Long division in ascending coefficients, using only a monic divisor."""
    require(g[-1] == 1, "nonmonic divisor")
    rem = list(f)
    quot = [g[-1]*0]*(len(f)-len(g)+1)
    for pos in reversed(range(len(quot))):
        q = rem.pop()
        quot[pos] = q
        for i, v in enumerate(g[:-1]):
            rem[i+pos] -= v*q
    return quot, rem


def model(y, a, b, d, f, g, x, t, u, c, s, r):
    """Recover the rational triangular section by solving six pivot equations.

    V and P are obtained by dividing Y twice by T. This construction does
    not expand T^2 or reuse polynomial arithmetic from the research scripts.
    """
    zero, one = a*0, y[-1]
    T = [zero]*8+[d, b, a, zero, one]
    require(len(y) == 33 and one == 1 and not y[31], "centered target")

    def section():
        q, _ = long_division(y, T)
        V, P = long_division(q, T)
        W, L = long_division(T, V)
        A, B, k, l = V[6], V[5], W[2], W[1]
        h = V[3]-A*l-B*k+2*k*l
        residual = [T[7]-V[3]-A*l-B*k, L[6]-f, L[5]-g,
                    P[11]-x*h, P[10], P[9]-A*P[11]]
        return residual, V, W, L, P

    for i, (slot, slope) in enumerate(((7, 3), (6, 3), (5, 3), (3, -2), (2, -2), (1, -2))):
        T[slot] = -section()[0][i]/slope
    residual, V, W, L, P = section()
    require(not any(residual) and not L[7], "triangular section")
    D = T[:]
    for i, h in enumerate(W):
        D[i] += t*h
    for i, h in enumerate((c, r, s)):
        D[i] += h
    octic = V[:]
    octic[0] -= u
    octic[1] -= x*(V[5]-W[1])
    octic[2] -= x*(V[6]-W[2])
    octic[4] -= x
    quotient, R = long_division(y, D)
    last, S = long_division(quotient, octic)
    require(all(last[i] == D[i]+(x*octic[i] if i <= 8 else zero)
                for i in (3, 5, 6, 7, 8, 9, 10, 11, 12)), "last factor")
    output = [S[i] for i in (7, 6, 5, 3)]
    output.extend(R[i]-(R[8]*octic[i] if i <= 8 else zero) for i in (11, 10, 9, 7, 6, 5, 3))
    return output, V, W


def special():
    ring = ctx("abdfgxtucsrw")
    a, b, d, f, g, x, t, u, c, s, r, w = ring.gens()
    y = [a*0]*32+[ring.constant(1)]
    y[29] = w
    out, V, W = model(y, a, b, d, f, g, x, t, u, c, s, r)
    weights = (2, 3, 4, 6, 7, 4, 8, 8, 12, 10, 11, 3)
    degrees = (13, 14, 15, 17, 21, 22, 23, 25, 26, 27, 29)
    homogeneity(out, weights, degrees, 31)
    return out, V, W


def dot(m, w):
    return sum(i*j for i, j in zip(m, w, strict=True))


def homogeneity(polys, weights, degrees, prime):
    for poly, deg in zip(polys, degrees, strict=True):
        require(all(dot(mm, weights) == deg and int(v.q) % prime for mm, v in poly.to_dict().items()),
                f"nonhomogeneous or nonintegral polynomial, degree {deg}")


def part(poly, weights, target=None):
    terms = poly.to_dict()
    if not terms:
        return poly
    if target is None:
        target = min(dot(mon, weights) for mon in terms)
    return poly.context().from_dict({m: v for m, v in terms.items() if dot(m, weights) == target})


def substitute(poly, changes):
    ring = poly.context()
    values = list(ring.gens())
    names = list(ring.names())
    for key, z in changes.items():
        values[names.index(key)] = ring.constant(z) if type(z) is int else z
    return poly.compose(*values)


def project(poly, ring, transform):
    """Map exponent vectors across rings. No accidental term collision."""
    data = {}
    for m, q in poly.to_dict().items():
        n = transform(m)
        if n is None:
            continue
        require(n not in data and min(n) >= 0, "noninjective exponent change")
        data[n] = q
    return ring.from_dict(data)


def reduce_mod(poly, p=31):
    ring = poly.context()
    data = {}
    for powers, value in poly.to_dict().items():
        require(int(value.q) % p, "bad reduction denominator")
        c = int(value.p)*pow(int(value.q), -1, p) % p
        if c:
            factors = tuple(sorted((key, int(i)) for key, i in zip(ring.names(), powers, strict=True) if i))
            data[factors] = c
    return data


def encoded(poly):
    return tuple(sorted(poly.items()))


def parse_poly(text, variables, p):
    require(re.fullmatch(r"[0-9A-Za-z*^+-]+", text), "input grammar")
    ans = Counter()
    for s in re.findall(r"[+-]?[^+-]+", text):
        c = -1 if s.startswith("-") else 1
        powers = Counter()
        for token in s.lstrip("+-").split("*"):
            if token.isdecimal():
                c *= int(token)
            else:
                var, _, e = token.partition("^")
                require(var in variables, "undeclared variable")
                powers[var] += int(e or 1)
        ans[tuple(sorted(powers.items()))] += c
    return {m: c % p for m, c in ans.items() if c % p}


def poles(row, u, c, du, dc):
    """Only affine dependence, in disjoint sets of rows, permits slope reduction."""
    ans = []
    for j, poly in enumerate(row):
        i, k = du, dc
        require(poly.degrees()[i] <= int(1 <= j <= 3), "u affinity")
        require(poly.degrees()[k] <= int(j >= 4), "c affinity")
        if u and 1 <= j <= 3:
            poly = poly.derivative(i)
        if c and j >= 4:
            poly = poly.derivative(k)
        ans.append(poly)
    return ans


class Ledger:
    def __init__(self, root, group, p=31):
        self.folder = root/("reflection_" + group)
        self.p = p
        self.seen = set()
        self.count = Counter()

    def read(self, name, expected, guard=None, rename=None):
        p = self.p
        lines = (self.folder/(name+".in")).read_text().splitlines()
        fields = lines[0].split(",")
        require(len(fields) == len(set(fields)) and int(lines[1]) == p, name + " field")
        exported = [parse_poly(s, fields, p) for s in "".join(lines[2:]).split(",")]
        computed = []
        for z in expected:
            if not z:
                continue
            if rename:
                z = {tuple(sorted((rename.get(k, k), e) for k, e in m)): c for m, c in z.items()}
            computed.append(z)
        if guard:
            require("j" in fields, name + " inverse witness")
            computed.append(parse_poly(guard, fields, p))
        require(Counter(map(encoded, computed)) == Counter(map(encoded, exported)),
                f"wrong normalized equations: {self.folder.name}/{name}")
        require(name not in self.seen, "duplicate task " + name)
        self.seen.add(name)
        self.count["with inverse" if guard else "direct"] += 1

    def scheme(self, rows, sub):
        return [reduce_mod(substitute(pp, sub), self.p) for pp in rows]

    def reject_constant(self, reduced):
        impossible = any(set(q) == {()} for q in reduced)
        self.count["constant contradiction"] += int(impossible)
        return impossible

    def done(self):
        files = {f.stem for f in self.folder.glob("*.in")}
        require(self.seen == files, "unmatched charts: " + str(sorted(files ^ self.seen)))
        print(self.folder.name, len(files), dict(self.count), flush=True)


def anchors(ordered):
    for i, var in enumerate(ordered):
        yield var, {**dict.fromkeys(ordered[:i], 0), var: 1}


def odd_sectors(rows, odd, rest):
    """One nonzero odd coordinate, or an even unit and an odd first direction."""
    names = rows[0].context().names()
    for pivot, values in anchors(odd):
        yield pivot, "", rows, values
        for normal in rest:
            jets = []
            for row in rows:
                degree = lambda mm: sum(mm[names.index(v)] for v in odd)
                parity = {degree(m) % 2 for m in row.monoms()}
                require(len(parity) == 1, "odd sector has mixed parity")
                jets.append(row.context().from_dict({m: q for m, q in row.to_dict().items()
                                                    if degree(m) == next(iter(parity))}))
            yield pivot, normal, jets, {**values, normal: 1}


def ninth(root, model_data):
    rows, V, W = model_data
    out = [substitute(z, {"a": 0, "w": 0}) for z in rows]
    _, b, *_, c, s, r, w = out[0].context().gens()
    A, B, C = [substitute(V[i], {"a": 0, "w": 0}) for i in (6, 5, 4)]
    k, l = [substitute(W[i], {"a": 0, "w": 0}) for i in (2, 1)]
    out[6] -= A*out[4]
    out[7] += -A*out[6]-B*out[5]-C*out[4]+c*out[0]
    out[10] -= k*out[9]+l*out[8]
    q = ctx("hdfvxtucsr")
    def move(m):
        return ((m[1]+m[4]+m[10])//2,) + m[2:11]

    raw = [project(z, q, move) for z in out]
    require(not raw[4].derivative(7), "residual eleven must stay")
    h, d, f, v, x, t, u, c, s, r = q.gens()
    require(raw[0] == 2*f*v/3-20*h*(2*d+x), "ninth axis")
    weights = (3, 2, 3, 2, 2, 4, 4, 6, 5, 4)
    homogeneity(raw, weights, (5, 7, 6, 7, 9, 11, 10, 11, 13, 12, 13), 31)
    ledger = Ledger(root, "free_ninth")
    for first, unit, ps, sub in odd_sectors(raw, "hfs", "dxvtr"):
        for up, cp in product(range(2), repeat=2):
            chart = unit + first + str(up) + str(cp)
            reduced = poles(ps, up, False, 6, 7)
            if cp:
                reduced[5:] = [z.derivative(7) for z in reduced[5:]]
            cuts = {**sub, **({"u": 0} if up else {}), **({"c": 0} if cp else {})}
            data = ledger.scheme(reduced, cuts)
            if ledger.reject_constant(data):
                continue
            if chart in ("xs10", "vs00", "rf00"):
                for var in q.names():
                    if var not in cuts:
                        ledger.read(chart+var, data, f"j*{var}-1")
            else:
                ledger.read(chart, data)
    ledger.done()
    return raw


def tenth_g(root, model_data):
    rows = [substitute(z, {"b": 0, "w": 0, "f": 0}) for z in model_data[0]]
    a, _, _, _, g, *_ = rows[0].context().gens()
    require(not rows[0] and rows[2].derivative(7) == g, "exactly removable quotient")
    rows[3] -= 3*a*rows[2]
    q = ctx("adxrstch")
    def move(m):
        require(m[7] == 0, "retained u term")
        return m[0], m[2], m[5], m[10], m[9], m[6], m[8], (m[4]+m[10])//2

    raw = [project(rows[i], q, move) for i in (1, 3, 4, 5, 6, 7, 8, 9, 10)]
    weights = (1, 2, 2, 2, 5, 4, 6, 7)
    homogeneity(raw, weights, (7, 5, 7, 11, 8, 9, 13, 10, 11), 31)
    require(all(z.degrees()[6] <= int(i >= 3) for i, z in enumerate(raw)), "c poles")
    ledger = Ledger(root, "free_tenth_g")
    for first, unit, ps, sub in odd_sectors(raw, "ahs", "dxrt"):
        for cp in range(2):
            chart = "g"+str(q.names().index(first))+str(q.names().index(unit) if unit else 0)+str(cp)
            cuts = {**sub, **({"c": 0} if cp else {})}
            data = ledger.scheme(ps[:3]+[z.derivative(6) for z in ps[3:]] if cp else ps, cuts)
            if ledger.reject_constant(data):
                continue
            if chart == "g030":
                for var in q.names():
                    if var not in cuts:
                        ledger.read(chart+var, data, f"j*{var}-1")
            else:
                ledger.read(chart, data)
    ledger.done()
    return raw


def same_mod(u, v, p=31):
    require(not reduce_mod(u-v, p), f"wrong initial form {u} versus {v}")


def check_ninth_and_g(nine, gs):
    h, d, f, v, x, t, u, c, s, r = nine[0].context().gens()
    require(nine[1].derivative(6) == f and nine[3].derivative(6) == 3*f-20*h,
            "xs10 and vs00 u slopes")
    require(nine[1].derivative(8) == -x and nine[3].derivative(8) == 5*x,
            "xs10 and vs00 s slopes")
    for z in (nine[1], nine[3]):
        require(not substitute(z, {"s": 0, "f": 0, "h": 0}), "xs10 intercept")
    probe = substitute(nine[3]+5*nine[1], {"f": 0})
    require(not probe % h, "vs00 exact divisibility")
    cut = {k: int(k == "v") for k in h.context().names()}
    require(substitute(probe//h, cut) == fmpq(8, 3), "vs00 nonzero coefficient")

    def limit(z, changes, div, wt):
        z = substitute(z, changes)
        if not z % div:
            z //= div
        return part(z, wt)

    raw = [limit(z, {"h": h*f, "s": s*f, "r": 1}, f, (8, 2, 3, 10, 6, 4, 4, 6, 6, 0))
           for z in nine]
    expected = [22*h*d+11*v, 2*d**2+u, 22*d**3+12*f**2+30*x, 28*d**2+3*u,
                3*d**3+9*f**2+2*s, h+23*d**4+29*d*d*t+9*d*f**2+30*t**2,
                4*d**3+10*f**2+2*c, 29*(d*d+t), 15*d**3+25*d*t+23*f**2+9*c]
    for z, y in zip(raw[:8]+[raw[10]], expected, strict=True):
        same_mod(z, y)
    require((2*3-28) % 31 and (10*9-2*23) % 31, "rf00 minors")
    a, d, x, r, s, t, c, h = gs[0].context().gens()
    head = [limit(z, {"h": h*a, "s": s*a, "r": 1}, a, (1, 2, 4, 0, 6, 4, 6, 10))
            for z in gs]
    same_mod(head[4].derivative(6), c*0+2)
    cut = {"c": -substitute(head[4], {"c": 0})/2}
    three = [substitute(head[j], cut) for j in (0, 7, 8)]
    # Positive weight normalization. The a=0 chart forces d=t=0 directly.
    same_mod(substitute(three[0], {"a": 0}), 22*d**3)
    same_mod(substitute(three[1], {"a": 0, "d": 0}), 28*t**2)
    # On a=1 compute the resultant over Q then reduce, with fixed t degrees.
    p, q, z = [substitute(vv, {"a": 1}) for vv in three]
    require(not p.derivative(5) and q.degrees()[5] == z.degrees()[5] == 2, "g030 degree")
    def as_poly(pp):
        v = nmod_poly([], 31)
        for m, coeff in reduce_mod(pp).items():
            require(not m or (len(m) == 1 and m[0][0] == "d"), "nonunivariate")
            v[m[0][1] if m else 0] = coeff
        return v
    require(as_poly(p).gcd(as_poly(q.resultant(z, 5))) == 1, "g030 projective exclusion")
    for z, y in zip(head[1:4], (8*x, 2*s, h), strict=True):
        same_mod(substitute(z, {"a": 0, "d": 0, "t": 0, "c": 0}), y)
    require(not substitute(head[4], {"a": 0, "d": 0, "t": 0, "c": 0}), "remaining g030 variable")
    print("ninth and tenth-g exceptional weighted reductions checked", flush=True)


def square_zero(rows, symbols):
    ring = rows[0].context()
    indices = [ring.names().index(t) for t in symbols]
    for z in rows:
        support = {sum(m[i] for i in indices) for m in z.monoms()}
        require(len(support) <= 1 and support <= {0, 1}, "direction grading")
    return rows+[ring.gen(i)*ring.gen(j) for i, j in combinations_with_replacement(indices, 2)]


def projective(ledger, prefix, forms, symbols, cuts):
    for pivot, sub in anchors(symbols):
        data = ledger.scheme(forms, {**cuts, **sub})
        if not ledger.reject_constant(data):
            ledger.read(prefix+pivot, data)


def refined_c(rows, xu, cx, sx, rx):
    """Take the first jet at z=1/c=0 after adding c times the paired equations."""
    ring = rows[0].context()
    x, u, c, s, r = [ring.gen(i) for i in (xu, xu+2, cx, sx, rx)]
    t = ring.gen(xu+1)

    def at(z):
        return substitute(z, {"x": 0, "u": 2*t, "s": 0, "r": 0, "c": 0})

    ds, dr = -at(rows[5])/2, -at(rows[6])/2
    require(rows[5].derivative(cx) == 2*s and rows[6].derivative(cx) == 2*r,
            "two low shift slopes")
    answer = [at(z.derivative(cx)) for z in rows[8:11]]+[at(rows[0])]
    for i in (4, 7, 8, 9, 10):
        coeff = rows[i].derivative(cx)+(rows[i-7] if i >= 7 else 0)
        require(not at(coeff), "uncancelled c term")
        first = sum(v*at(coeff.derivative(idx))
                    for idx, v in ((xu, x), (xu+2, u), (sx, ds), (rx, dr)))
        answer.append(at(rows[i])+first)
    return answer


def tenth(root, model_data):
    # Keep the complete ordinary odd jet, with the tenth slot still a variable.
    ring = ctx("adfxtucswbgr")
    a, d, f, x, t, u, c, s, w, b, g, r = ring.gens()
    def odd_jet(mon):
        if mon[1]+mon[4]+mon[10]+mon[11] > 1:
            return None
        return tuple(mon[i] for i in (0, 2, 3, 5, 6, 7, 8, 9, 11, 1, 4, 10))

    rows = [substitute(project(z, ring, odd_jet), {"b": b+3*w/8}) for z in model_data[0]]
    for i, k in ((3, 1), (7, 2), (10, 1)):
        rows[i] -= rows[i-2]*w*k/8
    deg = (5, 7, 6, 7, 9, 11, 10, 11, 13, 12, 13)
    homogeneity(rows, (1, 2, 3, 2, 4, 4, 6, 5, 0, 0, 2, 4), deg, 31)
    rescaled, jet = [], []
    for z, k in zip(rows, deg, strict=True):
        def shifted(m):
            diff = m[0]+m[2]+m[7]-2*m[8]-k % 2
            require(diff >= 0 and diff % 2 == 0, "singular odd rescaling")
            return (diff//2,) + m[1:]

        rescaled.append(project(z, ring, shifted))
        jet.append(part(z, (1, 0, 1, 0, 0, 0, 0, 1, -2, 0, 0, 0), k % 2))
    ledger = Ledger(root, "tenth_complete")
    ledger.read("affine", ledger.scheme(square_zero(rows, "wbgr"), {"a": 1}))
    refined = {"te0001w", "te0001b", "te0101w", "te0401w"}
    exceptions = {
        "te0401b": ("dfxgsr", 0), "te0411b": ("dfxgsr", 0),
        "te1000w": ("dxtusbgr", 7), "te1001w": ("dxtusbgr", 7),
        "te2000w": ("dxtcbgr", 9), "te2010w": ("dtcbgr", 9),
        "te0300b": ("dtc", 0), "te0310r": ("dtcfs", 0), "te2310b": ("dtcrg", 0),
    }
    hit = set()
    for i, (_, scale) in enumerate(anchors("afs")):
        for unit in ("", "d", "x", "t"):
            key = ring.names().index(unit) if unit else 0
            for up, cp in product((0, 1), repeat=2):
                if (i, key, up, cp) == (0, 0, 0, 0):
                    continue
                base = {**scale, **({unit: 1} if unit else {}),
                        **({"u": 0} if up else {}), **({"c": 0} if cp else {})}
                data = poles(jet if unit else rows, up, cp, 5, 6)
                for pivot, sub in anchors("wbgr"):
                    tag = f"te{i}{key}{up}{cp}{pivot}"
                    cut = {**base, **sub}
                    system = ledger.scheme(data, cut)
                    if ledger.reject_constant(system):
                        continue
                    if tag in refined:
                        hit.add(tag)
                        continue
                    if tag in exceptions:
                        hit.add(tag)
                        targets, val = exceptions[tag]
                        for var in targets:
                            require(var not in cut, "inconsistent inverse guard")
                            extra = f"+{31-val}*j" if var == "b" and val else ""
                            ledger.read(tag+"_"+var, system, f"j*{var}{extra}-1")
                    else:
                        ledger.read(tag, system)
    require(hit == refined | set(exceptions), "missed tenth corner")

    def triangular(polys, divided):
        transformed = list(polys)
        transformed[6] += 2*a*transformed[4]
        transformed[7] += (2 if divided else 2*a)*transformed[6]+2*b*transformed[5]
        transformed[7] -= (3*(a if divided else a*a)-2*d)*transformed[4]
        return transformed

    low = triangular(rows, False)
    lifted = triangular(rescaled, True)
    for tag in sorted(refined):
        key, pivot = int(tag[3]), tag[-1]
        forms = refined_c(lifted if key else low, 3, 6, 7, 11)
        cut = {"a": int(not key), "c": 0, "s": 0, "r": 0, pivot: 1}
        if key:
            cut[ring.names()[key]] = 1
        if pivot == "b":
            cut["w"] = 0
        ledger.read("ccz"+str(key)+pivot, ledger.scheme(forms, cut))

    # Two unit f corners. The determinant eliminating c*x is taken over Q.
    pf = [substitute(z, {"f": 1, "w": 1, "b": b+fmpq(1, 40)}) for z in low]
    wt = (2, 1, 0, 1, 2, 2, 0, 1, 0, 3, 4, 2)
    head = [part(z, wt) for z in pf]
    projective(ledger, "f0", head, "adxtusbgr", {"f": 0, "w": 0})
    z = pf[10]-pf[3].derivative(5)*pf[8]
    high = pf[3]-pf[3].derivative(5)*pf[1]
    z -= (z.derivative(6).derivative(7)*pf[5]+z.derivative(6).derivative(11)*pf[6])/2
    u1, u2 = pf[4].derivative(6), z.derivative(6)+high
    require(not u1 % x and not u2 % x, "exact polar divisibility")
    det = substitute(z*(u1//x)-pf[4]*(u2//x), {"c": 0})
    polar = head[:4]+[v.derivative(6) for v in head[4:]]+[part(det, wt)]
    projective(ledger, "f1", polar, "adxtusbgr", {"f": 0, "w": 0, "c": 0})

    rs = [substitute(z, {"r": 1, "x": 1}) for z in lifted[4:]]
    wt1 = (1, 1, 1, 0, 2, 0, 3, 2, 1, 1, 1, 0)
    first = [part(z, wt1) for z in rs]
    for var in "adtcs":
        ledger.read("r0"+var, ledger.scheme(first, {var: 1}))
    wt2 = (6, 2, 1, 0, 4, 0, 6, 2, 0, 0, 0, 0)
    second = []
    for z in rs:
        least = min(dot(mm, wt1) for mm in z.monoms())
        change = project(z, ring, lambda m: m[:2]+(dot(m, wt1)-least,)+m[3:])
        h = part(change, wt2)
        h1 = substitute(h, {"f": 1})
        require(h == substitute(h1, {"w": f*f*w}), "common r-chart")
        second.append(h1)
    projective(ledger, "r1", second, "adtcsw", dict.fromkeys("fxubgr", 0))
    bs = [substitute(z, {"b": 1, "x": 1}) for z in lifted[4:]]
    wt3 = (4, 1, 0, 0, 2, 0, 3, 0, 4, 0, 0, 2)
    third = [substitute(part(z, wt3), {"f": 14, "g": 11, "s": 5}) for z in bs]
    projective(ledger, "s1", third, "adtcwr", dict.fromkeys("fxusbg", 0))
    ledger.done()
    return low, lifted


def balanced(root, model_data):
    ring = ctx("abdfgxtucsr")
    a, b, d, f, g, x, t, u, c, s, r = ring.gens()
    raw = [project(z, ring, lambda m: m[:-1] if not m[-1] else None) for z in model_data[0]]
    ordinary = (2, 3, 4, 6, 7, 4, 8, 8, 12, 10, 11)
    degrees = (13, 14, 15, 17, 21, 22, 23, 25, 26, 27, 29)
    homogeneity(raw, ordinary, degrees, 31)
    nrows, prows, qrows = [], [], []
    lifted, pchart, s_chart = [], [], []
    for z, k in zip(raw, degrees, strict=True):
        eps, eta = k % 2, ((k-3*(k % 2))//2) % 2

        def powers(mon):
            gamma = mon[1]+mon[4]+mon[10]-eps
            require(gamma % 2 == 0 and gamma >= 0, "gamma parity")
            h = gamma//2
            delta = h+mon[0]+mon[3]+mon[9]-eta
            require(delta % 2 == 0 and delta >= 0, "delta parity")
            return h, delta//2

        # gamma^2/delta and delta^2 are the two small parameters. Taking
        # limits at the two coordinate axes, then their intersection.
        nrows.append(project(z, ring, lambda m: m if powers(m)[0] == 0 else None))
        prows.append(project(z, ring, lambda m: m if powers(m)[1] == 0 else None))
        qrows.append(project(z, ring, lambda m: m if powers(m) == (0, 0) else None))
        lifted.append(project(z, ring, lambda m: (powers(m)[1], powers(m)[0])+m[2:]))
        pchart.append(substitute(prows[-1], {"b": 1}))
        s_chart.append(substitute(project(z, ring,
            lambda m: (m[0], powers(m)[0])+m[2:9]+(powers(m)[1],m[10])), {"x": 1}))

    def triangle(rows, which):
        out = list(rows)
        out[6] += 2*(a if which == "q" else 0)*rows[4]
        out[7] += 2*(1 if which == "q" else a)*out[6]+2*rows[5]
        out[7] -= (3*(a if which == "q" else 0)-2*d)*rows[4]
        return out

    L, P = triangle(lifted, "q"), triangle(pchart, "p")
    ledger = Ledger(root, "balanced_complete")
    main = list(L)
    main[7] += c*L[0]
    main[10] -= 3*(L[9]+L[8])
    ledger.read("main", ledger.scheme(main, {"a": 1}), rename={"b": "h", "g": "v"})
    special = {"qtab01": "fgsr", "qtab11": "fgsr", "qxab00": "tc",
               "qxar10": "ftcs", "qxsb10": "gtcr"}
    reached = set()
    nraw = 0
    for tag, rows, groups in (("m", raw, ("abgr",)), ("n", nrows, ("afs", "bgr")),
                              ("p", prows, ("dxt", "bgr")), ("q", qrows, ("dxt", "afs", "bgr"))):
        for cases in product(*(list(anchors(group)) for group in groups)):
            name = tag+"".join(k for k, _ in cases)
            if name == "ma":
                continue
            sub = {k: val for _, bindings in cases for k, val in bindings.items()}
            for up, cp in product((0, 1), repeat=2):
                nraw += 1
                key = name+str(up)+str(cp)
                forms = poles(rows, up, cp, 7, 8)
                cuts = {**sub, **({"c": 0} if cp else {}), **({"u": 0} if up else {})}
                if ledger.reject_constant(ledger.scheme(forms, cuts)):
                    continue
                if key in ("nab01", "pdb01"):
                    reached.add(key)
                    continue
                if key == "mb01":
                    # The corrected fourth equation retains its intercept.
                    require(raw[4].derivative(8) == -40*a*b*x, "mb01 slope")
                    forms[4] = substitute(raw[4], {"c": 0})
                data = ledger.scheme(forms, cuts)
                if key in special:
                    reached.add(key)
                    for var in special[key]:
                        require(var not in cuts, "illegal inverse")
                        ledger.read(key+"_"+var, data, f"j*{var}-1")
                else:
                    ledger.read(key, data)
    require(nraw == 192 and reached == set(special) | {"nab01", "pdb01"}, "balance cases")

    for cp in (0, 1):
        cut = {"a": 1, "u": 0, **({"c": 0} if cp else {})}
        ledger.read("ab1"+str(cp), ledger.scheme(poles(L, True, cp, 7, 8), cut))
    for up, cp in product((0, 1), repeat=2):
        cut = {"a": 1, "b": 0, **({"u": 0} if up else {}), **({"c": 0} if cp else {})}
        forms = poles(raw, up, cp, 7, 8)
        for var in "gr":
            if not up and cp and var == "g":
                ledger.read("au01x", ledger.scheme(forms, cut), "j*g*x-1")
            else:
                ledger.read(f"au{up}{cp}{var}", ledger.scheme(forms, cut), f"j*{var}-1")

    for name, forms, cut in (("bsc", L, {"a": 1}), ("bsdp", P, {"b": 0, "d": 1})):
        ledger.read(name, ledger.scheme(refined_c(forms, 5, 8, 9, 10), cut))
    for tag, wt, values, units in (
            ("bxs", (4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 1), {"f": 14, "g": 11, "s": 5}, "abdtcr"),
            ("bxr", (3, 4, 1, 0, 0, 0, 2, 0, 3, 2, 0), {"f": 11, "g": 14, "r": 5}, "abdtcs")):
        forms = [part(substitute(z, {"x": 1}), wt) for z in L[4:]]
        projective(ledger, tag, forms, units, values)

    def edge(v):
        weights = (1, 1, v, 1, 1, 0, 2*v, 0, 3*v, 4*v+1, v+1)
        expected = (v+1, 3*v, 4*v+1, 2*v+1, 4*v, 4*v+2, 3*v+1)
        result = []
        for degree, z in zip(expected, s_chart[4:], strict=True):
            require(min(dot(m, weights) for m in z.monoms()) == degree, "edge minimum")
            result.append(part(z, weights))
        return result

    p1, p2, p3 = [edge(v) for v in (1, 2, 3)]
    for left, mid, right in zip(p1, p2, p3, strict=True):
        require(set(left.monoms()) & set(right.monoms()) == set(mid.monoms()),
                "interior weights")
    projective(ledger, "es", p1, "dtcsr", {})
    ledger.read("end3", ledger.scheme(p3, {"a": 7, "b": -7, "f": 4, "g": 1}))
    ledger.done()
    return raw, L, P, s_chart


def determinant(matrix):
    """Sparse cofactor expansion with the shortest row first."""
    if len(matrix) == 1:
        return matrix[0][0]
    i = min(range(len(matrix)), key=lambda k: sum(len(z) for z in matrix[k]))
    total = matrix[i][0]*0
    for j, z in enumerate(matrix[i]):
        if z:
            minor = [row[:j]+row[j+1:] for k, row in enumerate(matrix) if k != i]
            total += (-1)**(i+j)*z*determinant(minor)
    return total


def highest(poly, pos):
    return project(poly, poly.context(), lambda m:
                   m[:pos]+(0,)+m[pos+1:] if m[pos] == poly.degrees()[pos] else None)


def octic_system():
    # Homogeneous component extraction. The spare letter m carries Y26
    # during extraction. It is reused for the additional direction later.
    ring = ctx("abfgxtucsrnm")
    a, b, f, g, x, t, u, c, s, r, n, m = ring.gens()
    one = ring.constant(1)
    target = [a*0]*32+[one]
    target[26], target[27] = m, n
    raw = model(target, a, b, one, f, g, x, t, u, c, s, r)[0]
    # Grading by first direction, second direction, and Y26.
    def block(z, da, db, dq):
        def grade(mon):
            ia = mon[0]+mon[2]+mon[8]+mon[10]
            ib = mon[1]+mon[3]+mon[9]+mon[10]
            return mon[:-1]+(0,) if (ia, ib, mon[11]) == (da, db, dq) else None
        return project(z, ring, grade)

    MB = [block(raw[i], 0, 1, 0) for i in (2, 6, 9)]
    selected = [raw[i] for i in (1, 5, 8, 0, 3, 4, 7, 10)]
    common = [block(z, 1, int(i >= 3), 0) for i, z in enumerate(selected)]
    P = [block(z, 0, 2+int(i >= 3), 0) for i, z in enumerate(selected)]
    Q = [block(z, 0, int(i >= 3), 1) for i, z in enumerate(selected)]
    for z, y in zip(common[:3], MB, strict=True):
        require(substitute(z, {"a": b, "f": g, "s": r}) == y, "equal directional rows")
    require(MB[0].derivative(6) == g and all(not y.derivative(6) for y in MB[1:]),
            "u dependence in M")
    return MB, common, P, Q


def octic(root):
    MB, base, P, Q = octic_system()
    ledger = Ledger(root, "octic_rank", 10007)
    ring = MB[0].context()
    a, b, f, g, x, t, u, c, s, r, n, m = ring.gens()
    for prefix, column in (("p", P), ("q", Q)):
        equations = [z+m*d for z, d in zip(base, column, strict=True)]
        sq = square_zero(MB+equations, "afsnm")
        for j, (_, sub) in enumerate(anchors("bgr")):
            ledger.read(f"{prefix}sq{j}", ledger.scheme(sq, sub))
        matrix = [[z.derivative(i) for i in (0, 2, 8, 10, 11)] for z in equations]
        for i, row in enumerate(matrix):
            require(all(v.degrees()[6] <= int(i in (0, 4)) for v in row), "u degree in R")
        free = [[g*z-MB[0]*z.derivative(6) for z in row] if i in (0, 4) else row
                for i, row in enumerate(matrix)]
        require(all(not z.derivative(6) for row in free for z in row), "u elimination")
        topx, topu = [], []
        for chosen in combinations(range(8), 5):
            dx = determinant([free[i] for i in chosen])
            du = determinant([matrix[i] for i in chosen])
            require(du.degrees()[6] == len(set(chosen) & {0, 4}), "projective u degree")
            projective_top = determinant(
                [[z.derivative(6) for z in matrix[i]] if i in (0, 4) else matrix[i] for i in chosen])
            require(highest(du, 6) == projective_top, "projective u determinant")
            topx.append(highest(dx, 4))
            topu.append(projective_top)
        for j, (_, sub) in enumerate(anchors("bgr")):
            ledger.read(f"{prefix}x{j}", ledger.scheme(MB[1:]+topx, sub))
        for j, (_, sub) in enumerate(anchors("br")):
            ledger.read(f"{prefix}u{j}", ledger.scheme(MB[1:]+topu, {**sub, "g": 0}))
    ledger.done()
    return MB, base, P, Q


def necessary(MB, base, column):
    """Build bivariate eliminants directly with signed maximal minors."""
    ring = MB[0].context()
    a, b, f, g, x, t, u, c, s, r, n, m = ring.gens()
    M = [[y.derivative(i) for i in (1, 3, 9)] for y in MB]
    v = [M[1][i-2]*M[2][i-1]-M[1][i-1]*M[2][i-2] for i in range(3)]
    replace_B = dict(zip("bgr", v, strict=True))
    rows = [z+m*col for z, col in zip(base, column, strict=True)]
    block = []
    for i in (1, 2, 5, 6, 7):
        raw = rows[i]
        if i >= 5:
            at_zero = substitute(raw, dict.fromkeys("bgr", 0))
            require(all(not at_zero.derivative(idx) for idx in (0, 2, 8, 11)), "zero cross-product")
        value = substitute(raw, replace_B)
        const = substitute(value, {"x": 0})
        row = [const.derivative(j) for j in (0, 2, 8, 10)]
        row.extend([value.derivative(4).derivative(10), const.derivative(11)])
        require(value == sum(z*y for z, y in zip(row, (a, f, s, n, x*(120*a*v[0]+n), m))),
                "linearization")
        block.append(row)
    kernel = [(-1)**(k+1)*determinant([row[:k]+row[k+1:] for row in block]) for k in range(6)]
    for row in block:
        require(not sum(y*z for y, z in zip(row, kernel)), "Cramer kernel")
    den = 120*kernel[0]*v[0]+kernel[3]
    num = kernel[4]
    require(6*base[3] == 4*f*g-(120*a*b+n)*(x*x+6*x+6), "third row")
    forms = [4*kernel[1]*v[1]-(x+6)*num-6*den+6*substitute(column[3], replace_B)*kernel[5]]
    for idx in (0, 4):
        h = rows[idx]*g-MB[0]*rows[idx].derivative(6)
        require(not h.derivative(6), "u cancellation")
        h = substitute(h, replace_B)
        forms.append(sum(h.derivative(i)*kernel[j]
                         for j, i in enumerate((0, 2, 8, 10, None, 11)) if i is not None))

    def compress(z):
        course = z.degrees()[4]
        require(course >= 0, "homogenization")
        answer = a*0
        for k in range(course+1):
            terms = project(z, ring, lambda mon:
                            mon[:4]+(0,)+mon[5:] if mon[4] == k else None)
            answer += terms*num**k*den**(course-k)
        poly = {}
        for mon, coeff in answer.to_dict().items():
            require(sum(mon) == mon[5]+mon[7] and int(coeff.q) % 10007, "bivariate integrality")
            poly[(int(mon[5]), int(mon[7]))] = coeff
        return poly

    return [compress(h) for h in forms]


def modp(v, p):
    return int(v.p)*pow(int(v.q), -1, p) % p


def newton_directions(poly, p):
    # Find all nonnegative outer normals by supporting lines on the set
    # of top c exponents, without providing the manuscript vertices.
    from math import gcd
    best = {}
    for (i, j) in poly:
        best[i] = max(j, best.get(i, -1))
    points = list(best.items())
    require((max(best), 0) in poly and best[max(best)] == 0, "extreme t coefficient")
    require(best[0] == max(best.values()), "extreme c coefficient")
    directions = set()
    for (i, j), (k, l) in combinations(sorted(points), 2):
        if j < l:
            continue
        divisor = gcd(j-l, k-i)
        normal = (j-l)//divisor, (k-i)//divisor
        if all(dot(point, normal) <= dot((i, j), normal) for point in points):
            directions.add(normal)
    for direction in directions:
        high = max(dot(pt, direction) for pt in poly)
        active = sorted(pt for pt in poly if dot(pt, direction) == high)
        require(all(modp(poly[key], p) for key in (active[0], active[-1])), "nonunit vertex")
    return sorted(directions)


def edge_polynomial(data, v, p):
    k = max(dot(point, v) for point in data)
    points = sorted(point for point in data if dot(point, v) == k)
    i0 = points[0][0]
    projected = nmod_poly([], p)
    for i, j in points:
        power, remainder = divmod(i-i0, v[1])
        require(remainder == 0 and points[0][1]-j == v[0]*power, "primitive edge coordinates")
        projected[power] = modp(data[i, j], p)
    return projected


def branch_jet(forms, j, root, prime):
    """Compute a rational truncated substitution with no division by z."""
    order = 9
    def transformed(data):
        cap = max(2*a+j*b for a, b in data)
        levels = [fmpq_poly([]) for _ in range(order+1)]
        for (i, k), value in data.items():
            zpow = cap-2*i-j*k
            if zpow <= order:
                levels[zpow][i+((j-1)//2)*k] += value
        return levels
    rows = [transformed(data) for data in forms]
    require(not rows[0][0](root), "rational initial point")
    dv = rows[0][0].derivative()(root)
    require(modp(dv, prime), "nonunit derivative")
    guess = fmpq_poly([root])

    def ev(row, degree):
        return sum(q(guess)[degree-k] for k, q in enumerate(row[:degree+1]))

    for power in range(1, order+1):
        guess[power] = -ev(rows[0], power)/dv
        require(int(guess[power].q) % prime and not ev(rows[0], power), "integral rational jet")
    for row in rows[1:]:
        require(not ev(row, 0), "unexpected constant")
    for power in range(1, order+1):
        for i, row in enumerate(rows[1:], 1):
            residue = ev(row, power)
            if residue:
                require(modp(residue, prime), "first mismatch divisible by verification prime")
                return i, power, modp(residue, prime)
    raise ValueError("no mismatch through order nine")


def check_octic_boundary(MB, base, P, Q):
    prime = 10007
    require(all(prime % k for k in range(2, 101)), "verification prime")
    for label, column in (("P", P), ("Q", Q)):
        data = necessary(MB, base, column)
        edges = newton_directions(data[0], prime)
        require(edges == [(0, 1), (1, 2), (1, 4), (2, 3), (2, 5)], "Newton boundary")
        found = []
        for direction in edges:
            h, u, v = [edge_polynomial(z, direction, prime) for z in data]
            gcd = h.gcd(u).gcd(v)
            if gcd == 1:
                continue
            root = fmpq(-4, 3) if direction == (2, 3) else fmpq(-12)
            require(gcd == nmod_poly([-modp(root, prime), 1], prime), "edge gcd")
            found.append((direction, *branch_jet(data, direction[1], root, prime)))
        expected = ([((2, 3), 2, 1, 1139)] if label == "Q" else [])
        expected.append(((2, 5), 1, 9, 9840 if label == "P" else 7762))
        require(found == expected, f"{label} jet mismatch {found}")
        print(label, "support sizes", list(map(len, data)), "edge units", found, flush=True)


def no_common_root(polys, var="d", prime=31):
    g = nmod_poly([], prime)
    for z in polys:
        v = nmod_poly([], prime)
        for key, coeff in reduce_mod(z, prime).items():
            require(not key or (len(key) == 1 and key[0][0] == var), "nonunivariate eliminant")
            v[key[0][1] if key else 0] = coeff
        g = g.gcd(v)
    require(g == 1, "common factor")


def proportional(z, ref):
    lhs, rhs = reduce_mod(z), reduce_mod(ref)
    require(lhs.keys() == rhs.keys() and len(lhs), "different projective supports")
    require(len({value*pow(rhs[m], -1, 31) % 31 for m, value in lhs.items()}) == 1,
            "inequivalent projective polynomials")


def residue_at_x(rows, cut):
    """Common x=1 branch at the two characteristic-31 corners."""
    ring = rows[0].context()
    f, g, s, r, u = [ring.gen(ring.names().index(k)) for k in "fgsru"]
    data = [substitute(yy, cut) for yy in rows[:5]]
    expected = [11*(f*g+1), f*u+12*f-s-8, u*g+12*g-r-8,
                3*f*u+22*f*g+2*f+3*u*g+2*u+5*s+2*g+5*r+9, 2*s*r]
    for z, goal in zip(data, expected, strict=True):
        same_mod(z, goal)
    final = substitute(data[3], {"s": f*(u+12)-8, "r": g*(u+12)-8})
    # fg=-1 leaves an u multiple of an irreducible quadratic. A unit f
    # belongs to the odd residue field by the invariant ratio F/(a*x).
    same_mod(final*f, u*(8*f*f+2*f-8)+(8*u+22*f)*(f*g+1))
    require(pow(6, 15, 31) == 30 and 8*pow(12, -1, 31) % 31 == 11, "quadratic obstruction")
    require(11*14 % 31 == 30 and (14*12-8) % 31 == 5, "residual root pair")


def t_corner(rows, balanced):
    """The t=1, c-polar branches via the exact substitution z=1/c, xi=c*x."""
    ring = rows[0].context()
    a, d, f, g, x, c, s, r = [ring.gen(ring.names().index(k)) for k in "adfgxcsr"]
    shift = {"t": 1} if balanced else {"t": 1, "b": 1}
    data = [substitute(z, shift) for z in rows]
    data[7] += c*data[0]
    if balanced:
        data[10] -= 3*(data[8]+data[9])
    transformed = []
    for j, z in enumerate(data):
        k = ring.names().index("c")
        require(z.degrees()[k] <= 1, "t-corner c slope")
        z = substitute(z, {"c": 0})*c+z.derivative(k)
        z = substitute(z, {"x": c*x})
        if j in (0, 1, 2, 3, 4, 7):
            require(not z % c, "failed exact t-corner division")
            z //= c
        transformed.append(z)
    transformed[10] -= 2*transformed[7]
    selected = [transformed[j] for j in (0, 4, 5, 6, 7, 8, 9, 10)]
    if balanced:
        selected.append(transformed[1]*g-transformed[2]*f)
    wts = dict(a=1, b=1, d=1, w=1, f=3, g=3, x=2, c=3, s=6, r=6)
    weights = [wts.get(key, 0) for key in ring.names()]
    low = [part(z, weights) for z in selected]
    if not balanced:
        w = ring.gen(ring.names().index("w"))
        same_mod(low[0], 12*a*a+14*a*d+15*a*w+4*d*d+5*d*w)
        same_mod(low[4], 24*a+27*d+13*w)
        eq = substitute(low[0], {"w": -(24*a+27*d)/13})
        proportional(eq, a*a+7*a*d+27*d*d)
        require((7**2-4*27) % 31 == 3 and pow(3, 15, 31) == 30, "odd-field ratio")
        slices = [{"a": 0, "d": 0, "w": 0}]
        offsets = [(0, 0, 0, 0, 0)]
    else:
        b = ring.gen(ring.names().index("b"))
        same_mod(low[0], 12*a*a+25*a*b+14*a*d+22*b*d+4*d*d)
        same_mod(low[4], 24*a+20*b+27*d)
        same_mod(substitute(low[4], {"b": 5*a-6*d}), 0)
        proportional(substitute(low[0], {"b": 5*a-6*d}), (d-4*a)*(d-5*a))
        slices = [{"a": av, "d": dv, "b": 5*av-6*dv} for av, dv in ((0, 0), (1, 4), (1, 5))]
        offsets = [(0, 0, 0, 0, 0), (16, 17, 3, 17, 15), (12, 1, 22, 1, 19)]
    for i, (values, off) in enumerate(zip(slices, offsets, strict=True)):
        same_mod(substitute(low[1], values), 22*x)
        cut = {**values, "x": 0}
        k1, k2, k3, k4, k5 = off
        cond = [29*f+23*c+k1, 29*g+23*c+k2]
        if balanced:
            cond += [16*f+16*g+9*c+k3, k4*f+k5*g]
        else:
            cond += [10*f+10*g+23*c]
        for y, z in zip(low[5:], cond, strict=True):
            same_mod(substitute(y, cut), z)
        # The first two equations determine f,g in terms of c.
        reduced = [substitute(z, {"f": -(23*c+k1)/29, "g": -(23*c+k2)/29})
                   for z in cond[2:]]
        if i:
            no_common_root(reduced, "c")
        else:
            proportional(reduced[0], c)
            for z, v in zip(low[2:4], (s, r), strict=True):
                same_mod(substitute(z, {**cut, "c": 0}), 2*v)
    print("t-polar endpoint checked", "balanced" if balanced else "tenth", flush=True)


def tenth_extra(low, lifted):
    ring = low[0].context()
    a, d, f, x, t, u, c, s, w, b, g, r = ring.gens()
    t_corner(lifted, False)
    residue_at_x(lifted, {"a": 0, "x": 1, "b": 1, "d": 0, "t": 0, "c": 0, "w": 0})
    ps = [substitute(z, {"c": c+3*a/2, "s": 1, "w": 1, "b": b-fmpq(1, 24)}) for z in low]
    z0 = dict(a=0, d=0, f=0, t=0, c=0, b=0, g=0, r=0, u=0)
    require(substitute(ps[1], z0) == -x and substitute(ps[3], z0) == -5*x/24, "s-unit intercepts")
    require(ps[1].derivative(5) == f and ps[2].derivative(5) == g, "s-unit slopes")
    require(not (ps[0]-2*f*g/3) % a, "a coefficient")
    require(substitute(ps[3].derivative(5), {"a": 0, "b": 0}) == -f/8,
            "shifted s-unit slope")
    # At the first weight the pure-u row is not used.
    wt = (2, 4, 6, 4, 3, 0, 12, 0, 0, 10, 9, 8)
    mixed = ps[10]+ps[8]/8
    h = [part(z, wt) for z in ps+[mixed]]
    same_mod(h[0], a*(30*a**4+7*a*a*d+19*a*a*x+5*d*d+5*d*x+6*x*x))
    same_mod(h[8], -f-3*t*t)
    same_mod(h[11], 12*a**3+26*a*d+13*a*x)
    same_mod(h[9], 2*h[11]*t+11*f*t+21*t**3-g)
    at_a = {"a": 1, "t": 0, "f": 0, "g": 0, "x": -(12+26*d)/13}
    no_common_root([substitute(z, at_a) for z in (h[0], h[7])])
    no_common_root([substitute(z, {"a": 1, "x": 0}) for z in (h[0], h[11])])
    same_mod(substitute(h[7], {"a": 0, "f": -3*t*t, "g": -12*t**3}), 19*d**3+24*t**4)
    same_mod(h[4], 13*a*a*x+2*r)
    require(min(dot(mm, wt) for mm in (ps[1]+x-f*u).monoms()) > 9, "x comparison")
    require(min(dot(mm, wt) for mm in substitute(ps[2], {"u": 0}).monoms()) == 12, "g comparison")
    fine = (7, 4, 6, 9, 3, 3, 12, 0, 0, 10, 9, 8)
    same_mod(part(ps[0], fine), 5*a*d*d+11*f*g)
    same_mod(part(mixed, fine), 26*a*d+26*d*d*t-4*t*r)
    require((120+19*11*36) % 31, "remaining s-unit contradiction")
    # u-polar r chart. Before dividing by u the leading residuals are
    # -8, -1, 5. The two equations in b and w have invertible linear part.
    corner = dict(a=0, d=0, f=0, x=1, t=0, c=0, s=0, w=0, b=0, g=0, r=1, u=0)
    for z, target in zip(lifted[1:4], (-8, -1, 5), strict=True):
        require(substitute(z, corner) == target, "r intercept")
    for z, targets in zip((lifted[0], lifted[3].derivative(5)), ((11, 18), (2, 18)), strict=True):
        for idx, goal in zip((9, 8), targets, strict=True):
            same_mod(substitute(z.derivative(idx), corner), goal)
    require(9*18 % 31 and 11*8 % 31, "r chart w/f unit")
    print("tenth chart exceptional pivots checked", flush=True)


def tenth_companions(low, lifted):
    ring = low[0].context()
    a, d, f, x, t, u, c, s, w, b, g, r = ring.gens()
    require(all(pow(z, 15, 31) == 30 for z in (-231, 6, 3)), "31-adic nonsquares")
    cut = dict(a=1, x=0, f=0, g=0, s=0, r=0)
    mv = substitute(low[3].derivative(5), cut)
    require(mv == -120*d*b+5*w/2+100*b, "third polar slope")
    residual = substitute(low[0], {**cut, "w": 48*d*b-40*b})
    proportional(residual, b*(15*d*d-3*d+4))
    cut["a"] = 0
    require(substitute(lifted[8].derivative(6), cut) == 40*d**3, "lifted d coefficient")
    require(substitute(lifted[3].derivative(5), {**cut, "d": 0}) == 5*w/2, "lifted w coefficient")
    # The singular chart uses s as delta instead of a. Only the s-slot now
    # stores the square of delta. All four direction variables are retained.
    degrees = (5, 7, 6, 7)
    forms = []
    for z, k in zip(low[:4], degrees, strict=True):
        def change(m):
            degree = m[0]+m[2]+m[7]-2*m[8]-k % 2
            require(degree % 2 == 0 and degree >= 0, "s-chart integrality")
            return m[:7]+(degree//2,)+m[8:]
        forms.append(project(z, ring, change))
    point = {key: int(key in "xb") for key in ring.names()}
    require(not (forms[0]-2*f*g/3) % a, "singular s-chart")
    require(substitute((forms[0]-2*f*g/3)//a, point) == -20, "singular a pivot")
    require([substitute(z, point) for z in forms[1:4]] == [-1, -8, 5], "singular intercepts")
    require(not (substitute(forms[3].derivative(5), {"b": 1})-3*f) % a, "singular slope")

    # The x=b=1, r unit branch shares the last r-polar system via
    # (A, w, s) -> (121 A, 121 w/5, s/11).
    wr = (1, 1, 1, 0, 2, 0, 3, 2, 1, 1, 1, 0)
    wr2 = (6, 2, 1, 0, 4, 0, 6, 2, 0, 0, 0, 0)
    wb = (3, 1, 0, 0, 2, 0, 3, 1, 1, 0, 0, 0)
    for z, minimum in zip(lifted[4:], (2, 5, 3, 3, 6, 4, 4), strict=True):
        p = substitute(z, {"x": 1, "r": 1})
        require(min(dot(m, wr) for m in p.monoms()) == minimum, "r order")
        h = project(p, ring, lambda m: m[:2]+(dot(m, wr)-minimum,)+m[3:])
        goal = substitute(part(h, wr2), {"f": 1, "a": 121*a, "w": 121*w/5, "s": s/11})
        p = substitute(z, {"x": 1, "b": 1})
        test = substitute(part(p, wb), {"f": 11, "g": 14, "r": 5})
        proportional(test, goal)
    print("tenth remaining exceptional guards and common r system checked", flush=True)


def balanced_extra(raw, lchart, pchart, schart):
    ring = raw[0].context()
    a, b, d, f, g, x, t, u, c, s, r = ring.gens()
    t_corner(lchart, True)
    residue_at_x(lchart, dict(a=0, b=0, d=0, x=1, t=0, c=0))

    # mb01. After controlling c*s,c*r, adding c*S7 to the seventh row
    # exposes the unit coefficient of c*x. The original r11 intercept stays.
    lead = substitute(raw[7].derivative(8)+raw[0], {"s": 0, "r": 0})
    require(not lead % x, "mb01 cancellation")
    require(substitute(lead//x, {"a": 0, "b": 1}) == -20, "mb01 polar unit")
    require(raw[4].derivative(8) == -40*a*b*x, "mb01 intercept")
    require(raw[5].derivative(8) == 2*s and
            (raw[6]+2*a*raw[4]).derivative(8) == 2*r, "mb01 low shifts")

    # au01x. At a=1, b=f=x=s=r=0, the x slope for the compensated
    # difference is incompatible with the quadratic in d.
    corner = dict(a=1, b=0, f=0, x=0, s=0, r=0)
    slope6, slope5, slope3 = [substitute(z.derivative(8), corner) for z in raw[8:]]
    require(substitute(raw[0], {"a": 1, "b": 0}) == 2*f*g/3, "au01x f")
    require(substitute(raw[4], corner) == g*slope6/3+2*g**3/27, "au01x intercept")
    require(slope3-3*slope5 == 4*g*(30*d*d-50*d-3)/3, "au01x d polynomial")
    extra = raw[10].derivative(8)+raw[3]-3*(raw[9].derivative(8)+raw[2])
    require(substitute(extra.derivative(5), corner) == g*(-40*d+fmpq(100, 3)), "au01x derivative")
    no_common_root([30*d*d-50*d-3, -120*d+100])
    for z in [raw, lchart, pchart]:
        for i in range(1, 4):
            eq = z[7+i].derivative(8)+z[i]
            require(not substitute(eq, {"s": 0, "r": 0, "x": 0, "u": 2*t}),
                    "exact polar compensation")
    require(lchart[4].derivative(8) == -40*x, "bsc x coefficient")
    require((pchart[7].derivative(8)+pchart[0]) == x*(-20-120*a*d-20*a*x), "bsdp x coefficient")
    require(substitute(pchart[9].derivative(8), dict(d=1, x=0, s=0, r=0)) == 40-2*g-2*g*t,
            "bsdp g pivot")
    test = dict(a=1, f=0, g=0, s=0, x=0, r=0)
    require(substitute(lchart[3].derivative(7), test) == -20*b-120*d+100, "bsc H pivot")
    proportional(substitute(lchart[0], {**test, "b": 5-6*d}), (d-4)*(d-5))
    for dd, value in ((4, 15), (5, 19)):
        same_mod(substitute(lchart[1], {**test, "d": dd, "b": 5-6*dd}), value)

    # qxar10. The second normalization uses gamma=r_old, delta=a_old.
    def normalize(z, k):
        def change(mon):
            h = (mon[1]+mon[4]+mon[10]-k % 2)//2
            j = (h+mon[0]+mon[3]+mon[9]-((k-3*(k % 2))//2) % 2)//2
            return (j,)+mon[1:10]+(h,)
        return project(z, ring, change)

    ar = [normalize(z, k) for z, k in zip(raw[:4], (13, 14, 15, 17), strict=True)]
    point = {var: int(var == "x") for var in ring.names()}
    require([substitute(z, point) for z in ar] == [0, -8, -1, 5], "qxar intercepts")
    require(not (ar[0]-2*f*g/3) % b and substitute((ar[0]-2*f*g/3)//b, point) == -20,
            "qxar b coefficient")
    require(not (ar[3].derivative(7)-3*g) % b, "qxar u coefficient")

    # qxsb10. H survives in the first linear part.
    require([substitute(z, point) for z in schart[:4]] == [0, -1, -8, 5], "qxsb intercepts")
    require(schart[1].derivative(7) == f and schart[2].derivative(7) == g, "qxsb u slopes")
    require(part(schart[0], (1,)*11) == -20*(a+b), "qxsb first linear form")
    require(part(schart[3].derivative(7), (1,)*11) == -60*a-20*b+3*f, "qxsb second linear form")
    require((-60*7+20*7+3*4+5*4) % 31 == 0 and (8*4-1) % 31 == 0 and (40*7-1) % 31 == 0,
            "qxsb normalized ratios")
    middle = [part(z, (1, 1, 2, 1, 1, 0, 4, 0, 6, 9, 3)) for z in schart[4:]]
    same_mod(middle[0], 2*r)
    same_mod(middle[1], 4*d**3+2*c)
    same_mod(substitute(middle[3], {"r": 0}), 29*g*(d*d+t))
    same_mod(substitute(middle[6], {"r": 0}), g*(15*d**3+25*d*t+9*c))
    same_mod(middle[5], 30*g*s)
    require((15-25-18) % 31, "strict intermediate corner")
    print("balanced terminal guards, first-order polar corrections and middle weights checked", flush=True)


def shift_sign():
    """Check both signs against the full symbolic shifts of the ordered model."""
    ring = ctx(tuple("abdfgxtucsr")+tuple("Y"+str(k) for k in range(31)))
    a, b, d, f, g, x, t, u, c, s, r, *ys = ring.gens()
    y, w = ys[30], ys[29]
    equations = model(ys+[a*0, ring.constant(1)], a+3*y/8, b+3*w/8, d, f, g, x, t, u, c, s, r)[0]
    e1 = equations[1]
    e3 = equations[3]-(w*equations[1]+y*equations[2])/8
    # These identities already hold over Q before discarding any odd
    # degree >= 2, so they survive the first square-zero truncation.
    require(e1.derivative(9) == -x and e1.derivative(7) == f, "first equation")
    require(e3.derivative(9) == 5*x*b and e3.derivative(10) == 5*x*a, "third equation")
    require(not (e3+5*b*e1).derivative(9), "correct sign")
    require((e3-5*b*e1).derivative(9) == 10*x*b, "printed sign")
    print("Shift correction: E3 + 5*b*E1 eliminates s, printed minus leaves 10*x*b*s.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    args = parser.parse_args()
    root = args.inputs.resolve(strict=True)
    data = special()
    check_ninth_and_g(ninth(root, data), tenth_g(root, data))
    low, high = tenth(root, data)
    tenth_extra(low, high)
    tenth_companions(low, high)
    balanced_extra(*balanced(root, data))
    check_octic_boundary(*octic(root))
    shift_sign()
    print("All 335 input systems match the independent reconstruction.")


if __name__ == "__main__":
    main()
