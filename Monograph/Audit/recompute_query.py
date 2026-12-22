"""Symbolic checks of emitted open-box formulas for selected sizes.

Requires Python 3.10+ and Git. No SMT solver, sampling of real weights, or
decision procedure for the density question is used. This is a separate
check of the research generator, outside the Lean semantics theorems.
"""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
RESEARCH = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
FROZEN = "1751021eb809241104698ed18dc1e690f37560d5"
PATH = "MultiplicationBudget/degree32/global_query.py"
DIGEST = "f28563605c56492f852d745cae9d377d7f26375f503247639885593330546b96"


def require(test, message):
    if not test:
        raise ValueError(message)


def parse(raw):
    # Restricted S-expressions, sufficient for the pinned generator output.
    stack = [[]]
    for token in re.finditer(r"\(|\)|[^\s()]+", raw):
        word = token[0]
        if word == "(":
            stack.append([])
        elif word == ")":
            require(len(stack) > 1, "extra closing parenthesis")
            node = stack.pop()
            stack[-1].append(node)
        else:
            stack[-1].append(word)
    require(len(stack) == 1, "missing closing parenthesis")
    logic, assertion, check = stack[0]
    require(logic == ["set-logic", "NRA"] and check == ["check-sat"], "SMT commands")
    require(len(assertion) == 2 and assertion[0] == "assert", "single assertion")
    return assertion[1]


def rational(expr):
    if isinstance(expr, str):
        return Fraction(int(expr))
    if expr[0] == "-" and len(expr) == 2:
        return -rational(expr[1])
    require(expr[0] == "/" and len(expr) == 3, "rational constant")
    return rational(expr[1])/rational(expr[2])


def terms(expr):
    """Compare each degree-two polynomial as a multiset of symbolic monomials."""
    if isinstance(expr, str):
        return Counter([(expr,)])
    if expr[0] == "+":
        result = Counter()
        for arg in expr[1:]:
            result.update(terms(arg))
        return result
    require(expr[0] == "*" and len(expr) == 3 and all(isinstance(t, str) for t in expr),
            "expected a binary product of names")
    return Counter([tuple(sorted(expr[1:]))])


def layer(body, expected):
    require(body[0] == "let" and len(body) == 3, "layer syntax")
    assignments = body[1]
    require(len(assignments) == len(expected) and set(x for x, _ in assignments) == expected.keys(),
            "layer names")
    for name, rhs in assignments:
        require(terms(rhs) == expected[name], f"coefficient routing at {name}")
    return body[2]


def linear_terms(label, n):
    """1, X and the n earlier products, in chronological order."""
    rows = {f"{label}c{i}": Counter() for i in range(2**n+1)}
    rows[f"{label}c0"][(f"{label}w0",)] = 1
    rows[f"{label}c1"][(f"{label}w1",)] = 1
    for t in range(n):
        for i in range(2**(t+1)+1):
            factors = tuple(sorted((f"{label}w{t+2}", f"g{t}c{i}")))
            rows[f"{label}c{i}"][factors] += 1
    return rows


def product_terms(n):
    """Enumerate every pair once, accumulating by the sum of its exponents."""
    rows = {f"g{n}c{i}": Counter() for i in range(2**(n+1)+1)}
    for i in range(2**n+1):
        for j in range(2**n+1):
            rows[f"g{n}c{i+j}"][(f"a{n}c{i}", f"b{n}c{j}")] += 1
    return rows


def check(raw, m, degree, fixed=None, radius=None):
    op, declarations, body = parse(raw)
    ys = [f"y{i}" for i in range(degree+1)]
    if fixed is None:
        require(op == "exists" and declarations == [[x, "Real"] for x in ys+["radius"]],
                "center and radius quantifier")
        require(len(body) == 4 and body[:3] == ["and", ["not", ["=", ys[-1], "0"]],
                                               [">", "radius", "0"]], "open nonzero center")
        body = body[3]
    else:
        expected = list(zip(ys+["radius"], list(fixed)+[radius], strict=True))
        require(op == "let" and [(name, rational(v)) for name, v in declarations] == expected,
                "exact fixed box")
    require(len(body) == 2 and body[0] == "not", "no witness polarity")
    op, parameters, body = body[1]
    weights = [f"{tag}{k}w{i}" for k in range(m) for tag in "ab" for i in range(k+2)]
    weights.extend(f"outw{i}" for i in range(m+2))
    require(op == "exists" and parameters == [[x, "Real"] for x in weights],
            "real weight quantifier")
    assignments = 0
    for k in range(m):
        factors = linear_terms(f"a{k}", k) | linear_terms(f"b{k}", k)
        products = product_terms(k)
        body = layer(layer(body, factors), products)
        assignments += len(factors)+len(products)
    final = linear_terms("out", m)
    body = layer(body, final)
    cap = 2**m
    conditions = ["and", ["not", ["=", f"outc{degree}", "0"]] if degree <= cap else "false"]
    conditions.extend(["=", f"outc{j}", "0"] for j in range(degree+1, cap+1))
    for i, y in enumerate(ys):
        v = f"outc{i}" if i <= cap else "0"
        for a, b in ((y, v), (v, y)):
            conditions.append(["<", ["-", a, b], "radius"])
    require(body == conditions, "exact degree and strict open-box predicates")
    return len(weights), assignments+len(final), len(conditions)-1


def main():
    for rev in (RESEARCH, FROZEN):
        data = subprocess.check_output(["git", "-C", str(ROOT), "show", f"{rev}:{PATH}"])
        require(sha256(data).hexdigest() == DIGEST, f"{PATH} at {rev}")
    local = (ROOT/PATH).read_bytes().replace(b"\r\n", b"\n")
    require(sha256(local).hexdigest() == DIGEST, "modified local query")
    sentence = runpy.run_path(str(ROOT/PATH))["sentence"]
    cases = [(m, 2**m) for m in range(10)] + [(0, 0), (0, 2), (6, 0), (6, 32), (6, 65)]
    for m, degree in cases:
        text = sentence(m, degree)
        data = check(text, m, degree)
        if (m, degree) == (6, 32):
            print("6,32 free query SHA-256", sha256(text.encode("ascii")).hexdigest())
            print("weights, coefficient assignments, predicates", data)
    for m, degree in ((0, 0), (6, 32)):
        point = [Fraction((-1)**(k+1)*(k+2), k+3) for k in range(degree+1)]
        radius = Fraction(3, 7)
        check(sentence(m, degree, point, radius), m, degree, point, radius)
    print(len(cases), "free boxes and 2 fixed rational boxes checked symbolically")


if __name__ == "__main__":
    main()
